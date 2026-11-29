"""One-shot Fast Downward translator, embedded in the planner binary.

Fast Downward conditions are immutable and compare by value. Share equal
ground literals across actions instead of retaining a new object for every
precondition and effect. Keep mutable actions and condition lists separate.
The pool exists only during instantiation; it does not retain discarded facts
through later translation phases. No installed Fast Downward files change.
"""

import gc
import runpy
import sys


def compact_instantiation(instantiate, action_class):
    original = instantiate.instantiate
    constructor = action_class.__init__

    def instantiate_shared(*args, **kwargs):
        pool = {}
        intern = pool.setdefault

        def construct_shared(self, *args, **kwargs):
            constructor(self, *args, **kwargs)
            self.precondition[:] = [intern(fact, fact) for fact in self.precondition]
            for effects in (self.add_effects, self.del_effects):
                for index, (condition, fact) in enumerate(effects):
                    condition[:] = [intern(literal, literal) for literal in condition]
                    effects[index] = (condition, intern(fact, fact))

        action_class.__init__ = construct_shared
        try:
            return original(*args, **kwargs)
        finally:
            action_class.__init__ = constructor

    instantiate.instantiate = instantiate_shared


def main():
    # Reference counting releases acyclic objects immediately. Repeated cyclic
    # collection scans are expensive for this large, short-lived object graph.
    if sys.implementation.name == "cpython":
        gc.disable()
    from fast_downward.translate import instantiate, pddl

    compact_instantiation(instantiate, pddl.PropositionalAction)
    runpy.run_module("fast_downward.translate", run_name="__main__", alter_sys=True)


if __name__ == "__main__":
    main()
