import PlantedClique.Contiguity.Filtering
import PlantedClique.Contiguity.ReverseHypercontractivity
import PlantedClique.Contiguity.Weakening

/-!
# When rare events stay rare, only low degrees matter

The assumptions say that a planted object is hard to find, and not that it is hard to notice. What they give is that a
weakly planted law is *contiguous* to noise: a small test that almost never accepts noise seldom accepts a planted
instance. This folder shows why that is enough. It assumes no hardness, and both proofs use it.

1. After a little more noise, a contiguous law is *faint*: no small test is much larger on it, on average, than its root
   mean square on uniform signs (`faint_of_contiguous`).
2. At a low strength, the terms of high degree of a test are tiny on uniform signs. Their sum is a multiple of another
   test, so it is tiny on a faint law too (`faint_remainder`).
3. Of the terms of low degree, Bob's random signs and his filter remove all but those that are linear on every edge. So
   a test that reads a faint signal can hardly use any others (`faint_filtered`).

| File | Content | Paper |
|-|-|-|
| `Tests` | What a test is, and how to build one from another. | Section 8 |
| `Sampling` | Comparing the value of a test with a threshold. | in place of Lemma 13.8 |
| `Definitions` | Contiguous and faint laws. | Definition 10.5 |
| `Fourier` | The mean of a test, as a power series in the strength. | Equation (8.2) |
| `Weakening` | Step 1 above. | in place of Lemma 11.6(b) |
| `Remainder` | Step 2. | Lemma 10.6, for faint laws |
| `Filtering` | Step 3. | Lemma 9.2(b) |
| `ReverseHypercontractivity` | The tool with which both proofs get contiguity from hardness. | Lemma 13.9 |
-/
