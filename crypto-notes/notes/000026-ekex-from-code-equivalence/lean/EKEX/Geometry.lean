import EKEX.Geometry.DualContainment
import EKEX.Geometry.Frames
import EKEX.Geometry.Resampling
import EKEX.Geometry.Shortenings
import EKEX.Geometry.Typical

/-! # Random self-orthogonal codes

Nothing in this folder is about computation. It answers two questions about a uniform self-orthogonal code.

**Is it still uniform after a move?** By Witt's theorem (`witt_vector`, `witt_code`) any two such codes of one dimension differ by
an isometry, so a distribution that the isometries keep is uniform (`eq_randomCode`). Counting vectors by their norm
(`abs_num_norm_sub_le`) shows that ranks are as expected, except with negligible probability (`pr_not_detects`). So minors
(`close_minor`) and lengthenings (`close_lengthen`) are uniform. The same counts give the chance that given vectors are parity
checks (`abs_pr_le_dual`), and show that the code has no automorphism (`pr_automorphism`).

**Can one code stand for all?** The reduction is handed a single code and must make many from it, by isometries of a few
coordinates. So it needs the mean of any function over these to be close to its mean over all codes. Everything comes from one
fact: the images of two independent vectors under a uniform isometry are nearly independent (`Stable.near_orthogonal`).
Bessel's inequality then says that a function with many symmetries cannot depend much on any one vector. This is used twice.

* Applied to the lines of a plane, it shows that each forgotten dimension divides a variance by `p` (`Forgets.variance_le`).
  So resampling with `D` spare pairs of coordinates leaves about `p ^ (-D)` of the variance (`variance_resample_le`).
* Applied to the coordinates of a symmetric function, it shows that each further coordinate takes away a fixed share of the
  variance (`Decays.variance_le`), and that two shortenings of one code look partly independent (`Decays.two_shortenings`). -/
