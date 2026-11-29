"""Exercise the embedded helper against Fast Downward's actual action class."""

import sys
from types import SimpleNamespace

from fast_downward.translate import pddl

helper = {"__name__": "potoroo_translation"}
exec(compile(sys.argv[1], "translate.py", "exec"), helper)
constructor = pddl.PropositionalAction.__init__


def make_actions():
    actions = []
    for index in range(2):
        p = pddl.Atom("p", ["a"])
        q = pddl.Atom("q", ["a"])
        actions.append(
            pddl.PropositionalAction(
                str(index), [p, q.negate()], [([], p), ([q], p.negate()), ([p], q)], 3
            )
        )
    return actions


def contents(actions):
    return [(a.name, a.precondition, a.add_effects, a.del_effects, a.cost) for a in actions]


expected = contents(make_actions())
module = SimpleNamespace(instantiate=make_actions)
helper["compact_instantiation"](module, pddl.PropositionalAction)
assert pddl.PropositionalAction.__init__ is constructor
first, second = module.instantiate()
assert contents([first, second]) == expected
assert pddl.PropositionalAction.__init__ is constructor
assert first is not second
assert first.precondition is not second.precondition
assert first.precondition[0] is second.precondition[0]
assert first.precondition[1] is second.precondition[1]
assert first.add_effects[0][1] is first.precondition[0]
assert first.del_effects[0][1] is first.precondition[0]
assert first.add_effects[1][0][0] is first.precondition[0]
assert first.del_effects[0][0][0] is first.add_effects[1][1]
# Sharing immutable facts must not share mutable condition lists or actions.
first.add_effects[0][0].append(first.precondition[0])
assert second.add_effects[0][0] == []
assert first.add_effects[1][0] is not second.add_effects[1][0]
# Each instantiation owns a fresh pool, released when its call returns.
third, fourth = module.instantiate()
assert contents([third, fourth]) == expected
assert third.precondition[0] is not first.precondition[0]


def fail():
    make_actions()
    raise RuntimeError("instantiation failed")


module = SimpleNamespace(instantiate=fail)
helper["compact_instantiation"](module, pddl.PropositionalAction)
try:
    module.instantiate()
except RuntimeError as error:
    assert str(error) == "instantiation failed"
else:
    raise AssertionError("helper swallowed the translator exception")
assert pddl.PropositionalAction.__init__ is constructor
