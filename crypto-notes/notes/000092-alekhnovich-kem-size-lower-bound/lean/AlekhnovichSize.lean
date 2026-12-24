import AlekhnovichSize.Count
import AlekhnovichSize.Size
import AlekhnovichSize.Tightness
import AlekhnovichSize.Tightness.Example
import AlekhnovichSize.Keys
import AlekhnovichSize.Keys.Example
import AlekhnovichSize.LinearTests
import AlekhnovichSize.LinearTests.Example
import AlekhnovichSize.Sanity

/-!
# Why encryption from random codes is so large

The results are in `Statements`, in the language of `Definitions`. They are proved in

* `Count`: the constants (Section 2);
* `Size`: no efficient decryption beats the count (Section 3 and Appendix A);
* `Tightness`: the count can be attained (Remark A.12);
* `Keys`: cleverer keys do not avoid the square (Section 4 and Appendix B);
* `LinearTests`: linear tests force the square for every code (Appendix C).
-/
