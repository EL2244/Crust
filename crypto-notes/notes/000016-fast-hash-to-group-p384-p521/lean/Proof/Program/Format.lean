import Spec.Program
import Proof.Program.Prims
import Proof.Program.Check384
import Proof.Program.Check521
import Proof.Program.Check384Lanes
import Proof.Program.Check521Lanes
/-! # The formats of the four builds -/
namespace HashToGroup.Program
open Standards Sp800186 HashToGroup HashToGroup.Code Isa

def fmt {p : ℕ} [NeZero p] (B : Build) (wide : ℕ) (mono : ∀ {i j a}, B.mag i a → i ≤ j → B.mag j a) (Q : Pairs p) : Fmt (GF p) :=
  ⟨B.n, B.L, wide, B.mag, B.fe p, mono, B.pair, Q.mag, fun x => (Q.value x).1, fun x => (Q.value x).2, Q.mono⟩

def fmt384 (Q : Pairs P384.p) : Fmt (GF P384.p) := fmt B384 72 (fun h _ => h) Q
def fmt521 (Q : Pairs P521.p) : Fmt (GF P521.p) := fmt B521 98 NistP.Shell.P521.Cls.mono Q
def fmt384Lanes (Q : Pairs P384.p) : Fmt (GF P384.p) := fmt B384Lanes 72 (fun h _ => h) Q
def fmt521Lanes (Q : Pairs P521.p) : Fmt (GF P521.p) := fmt B521Lanes 98 NistP.Shell.P521.Cls.mono Q

theorem width384 (Q) : (fmt384 Q).width = width 6 48 72 12 := by funext k; cases k <;> rfl
theorem width521 (Q) : (fmt521 Q).width = width 9 66 98 18 := by funext k; cases k <;> rfl
theorem width384Lanes (Q) : (fmt384Lanes Q).width = width 6 48 72 16 := by funext k; cases k <;> rfl
theorem width521Lanes (Q) : (fmt521Lanes Q).width = width 9 66 98 56 := by funext k; cases k <;> rfl

end HashToGroup.Program
