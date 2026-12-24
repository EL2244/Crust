import MappingClasses.Trees.Main

/-!
# In bounded genus the graph is nearly a tree (Section 7.5)

This folder proves Proposition 7.8. If the dual graph has first Betti number `b`, then one can decide in time `(6b)!`
times a polynomial whether the ends of two classes can be matched. It starts from the finite data of `Graphs/Diagram`,
and contains no topology.

The graph is a core with trees hanging from it, and at most `6b` ends of the core lie at its branch points. We try every
way to match those ends. What remains is made of paths and trees, and colour refinement compares these in polynomial
time. The paper takes the two steps in the other order.

1. `Core`: the core, the trees, and the bound `6b`.
2. `Refinement`: refining a colouring of the ends, with regard to the permutations that each piece allows.
3. `Outward`: a stable colouring that leaves no choice on the core gives a matching.
4. `Guess`: the algorithm, and the proof that it is right (`matches_iff_accepts`).
5. `Main`: its running time.

Two files hold general facts: `Orbits` on permutations of coloured sets, and `Search` on exhaustive search.
-/
