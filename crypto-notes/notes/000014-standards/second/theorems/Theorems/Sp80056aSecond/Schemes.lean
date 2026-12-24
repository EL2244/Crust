import Theorems.Sp80056aSecond.Agree

/-! The schemes of the two texts derive the same keying material. What a scheme does not use is arbitrary here: `j` is
a key pair, `y` a public key, `c` a candidate, and `n`, `n'` are nonces. -/
namespace Standards.Sp80056aSecond.Agree
open Party Subcategory
variable {L : ℕ}

section
variable {S : Setting} {σ : Scheme} {A : Party}

def terms (d : {d : Direction // d.Allowed σ.sub}) (v : {v // S.Suffices v}) (kdm : KDM L) : Terms S σ L := ⟨d, d.2, v, v.2, kdm⟩

def view {c d} (s e : Pair S) (n : Bits) (s' : S.Key) (e' : Option S.Candidate) (n' : Option Bits) : View S c d A :=
  ⟨⟨fun _ => s, fun _ => e⟩, fun _ => n, ⟨fun _ => s', fun _ => e'⟩, fun _ => n'⟩

def derived (r : Except Error (Vector Bool L × (Party → Bits))) : Option (Vector Bool L) := r.toOption.map (·.1)

theorem toOption_bind {α β : Type} (x : Except Error α) (f : α → Except Error β) :
    (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by cases x <;> rfl

theorem toOption_orElse {α : Type} (e) (x : Option α) : (orElse e x).toOption = x := by cases x <;> rfl

theorem toOption_yes {α : Type} {p : Bool} (h : p) (x : p → Except Error α) :
    (provided p x).toOption = (x h).toOption.map fun a _ => a := by rw [provided, dif_yes h]; cases x h <;> rfl

theorem toOption_no {α : Type} {p : Bool} (h : ¬p) (x : p → Except Error α) :
    (provided p x).toOption = some fun h' => absurd h' h := by rw [provided, dif_no h]; rfl

theorem toOption_hybrid (e s : Except Error S.Secret) :
    (hybrid e s).toOption = (list s).bind fun s => (list e).map (· ++ s) := by cases e <;> cases s <;> rfl

theorem toOption_single (Z : Except Error S.Secret) : (single Z).toOption = list Z := by cases Z <;> rfl

variable (d v) (s e : Pair S) (n n' : Bits) (s' : S.Key) (e' : Option S.Candidate)

theorem nonce_arrives (p : Bool) : (provided p fun _ => orElse .absent (some n')).toOption = some fun _ => n' := by
  cases p
  exacts [congrArg some (funext nofun), rfl]

/-- A party that receives an ephemeral public key, and one that does not. -/
theorem receiving (h : σ.sub.ephemeral A.other) (KDM : Sp80056a.KeyDerivation L) :
    derived (actions S σ (terms d v fun Z _ => KDM Z) A (view s e n s' e' n')) = e'.bind fun c =>
      (S.validate v c).toOption.bind fun Q => (σ.Z ⟨fun _ => s, fun _ => e⟩ ⟨fun _ => s', fun _ => Q⟩ (A := A)).toOption.bind KDM := by
  simp only [derived, actions, terms, view, toOption_bind, toOption_yes h, nonce_arrives, toOption_orElse]
  simp [Option.map_bind, Option.bind_map, Option.bind_assoc, pure, Except.pure, Except.toOption]

theorem sending (h : ¬σ.sub.ephemeral A.other) (kdm : KDM L) :
    derived (actions S σ (terms d v kdm) A (view s e n s' e' n')) =
      (σ.Z ⟨fun _ => s, fun _ => e⟩ ⟨fun _ => s', fun h' => absurd h' h⟩ (A := A)).toOption.bind fun Z =>
        kdm Z fun P => if P = A then ephemData (S := S) (c := σ.sub) (P := A) (d := d.1) (fun _ => e.key) fun _ => n
          else ephemData (S := S) (P := A.other) (d := d.1) (fun h' => absurd h' h) fun _ => n' := by
  simp only [derived, actions, terms, view, toOption_bind, toOption_no h, nonce_arrives, toOption_orElse]
  simp [Option.map_bind, pure, Except.pure, Except.toOption]

/-- Party V of a C(0e, 2s) scheme without the nonce of party U. -/
theorem no_nonce (d v) (kdm : KDM L) :
    derived (actions S {sub := C0e2s, primitive := .DH} (terms d v kdm) V (view s e n s' e' none)) = none := rfl

end

local macro "scheme" first:term "," table:term : tactic => `(tactic| (
  first | rw [receiving _ _ _ _ _ _ _ _ (each rfl _)] | rw [receiving _ _ _ _ _ _ _ _ rfl] | rw [sending _ _ _ _ _ _ _ _ (by decide)]
  simp only [$first:term, $table:term, toOption_hybrid, toOption_single, ffcDH, eccCDH, ffcMQV, eccMQV, Option.bind_map,
    Function.comp_def, ← ffcValidate, ← eccValidate, Option.map_map, Option.bind_assoc, bind, Vector.toList_append]
  try rfl))

section
variable (KDM : Sp80056a.KeyDerivation L) (KDM' : Bits → Sp80056a.KeyDerivation L) (A : Party) (n n' : Bits)

section
variable (D : Sp80056a.FFC) (m : D.Method) (x : Sec1.Interval D.q) (k : D.KeyPair) (Y y : GF D.p) (t : Option ℕ)
  (j : Pair (ffc (up D))) (c : Option ℤ)

theorem dhHybrid1 (d) : derived (dhHybrid1 (up D) (terms d (ffcMethod m) fun Z _ => KDM Z) A (view ⟨x, y⟩ ⟨k.x, k.y⟩ n Y (t.map (↑)) n')) =
    Sp80056a.dhHybrid1 KDM D m x Y k t := by
  unfold Sp80056aSecond.dhHybrid1; scheme Sp80056a.dhHybrid1, Z_C2e2s_DH

theorem MQV2 (d) : derived (MQV2 (up D) (terms d (ffcMethod m) fun Z _ => KDM Z) A (view ⟨x, y⟩ ⟨k.x, k.y⟩ n Y (t.map (↑)) n')) =
    Sp80056a.MQV2 KDM D m x Y k t := by
  unfold Sp80056aSecond.MQV2; scheme Sp80056a.MQV2, Z_C2e2s_MQV

theorem dhEphem (d) : derived (dhEphem (up D) (terms d (ffcMethod m) fun Z _ => KDM Z) A (view j ⟨k.x, k.y⟩ n y (t.map (↑)) n')) =
    Sp80056a.dhEphem KDM D m k t := by
  unfold Sp80056aSecond.dhEphem; scheme Sp80056a.dhEphem, Z_C2e0s

theorem dhHybridOneFlow_U (d) : derived (dhHybridOneFlow (up D) (terms d (ffcMethod m) fun Z _ => KDM Z) U (view ⟨x, y⟩ ⟨k.x, k.y⟩ n Y c n')) =
    Sp80056a.dhHybridOneFlow.U KDM D x Y k := by
  unfold Sp80056aSecond.dhHybridOneFlow; scheme Sp80056a.dhHybridOneFlow.U, Z_C1e2s_DH_U

theorem dhHybridOneFlow_V (d) : derived (dhHybridOneFlow (up D) (terms d (ffcMethod m) fun Z _ => KDM Z) V (view ⟨x, y⟩ j n Y (t.map (↑)) n')) =
    Sp80056a.dhHybridOneFlow.V KDM D m x Y t := by
  unfold Sp80056aSecond.dhHybridOneFlow; scheme Sp80056a.dhHybridOneFlow.V, Z_C1e2s_DH_V

theorem MQV1_U (d) : derived (MQV1 (up D) (terms d (ffcMethod m) fun Z _ => KDM Z) U (view ⟨x, y⟩ ⟨k.x, k.y⟩ n Y c n')) =
    Sp80056a.MQV1.U KDM D x Y k := by
  unfold Sp80056aSecond.MQV1; scheme Sp80056a.MQV1.U, Z_C1e2s_MQV_U

theorem MQV1_V (d) : derived (MQV1 (up D) (terms d (ffcMethod m) fun Z _ => KDM Z) V (view ⟨k.x, k.y⟩ j n Y (t.map (↑)) n')) =
    Sp80056a.MQV1.V KDM D m k Y t := by
  unfold Sp80056aSecond.MQV1; scheme Sp80056a.MQV1.V, Z_C1e2s_MQV_V

theorem dhOneFlow_U (d) : derived (dhOneFlow (up D) (terms d (ffcMethod m) fun Z _ => KDM Z) U (view j ⟨k.x, k.y⟩ n Y c n')) =
    Sp80056a.dhOneFlow.U KDM D Y k := by
  unfold Sp80056aSecond.dhOneFlow; scheme Sp80056a.dhOneFlow.U, Z_C1e1s_U

theorem dhOneFlow_V (d) : derived (dhOneFlow (up D) (terms d (ffcMethod m) fun Z _ => KDM Z) V (view ⟨x, y⟩ j n Y (t.map (↑)) n')) =
    Sp80056a.dhOneFlow.V KDM D m x t := by
  unfold Sp80056aSecond.dhOneFlow; scheme Sp80056a.dhOneFlow.V, Z_C1e1s_V

theorem dhStatic_U (d) : derived (dhStatic (up D) (terms d (ffcMethod m) fun Z E => KDM' (E U) Z) U (view ⟨x, y⟩ j n Y c n')) =
    Sp80056a.dhStatic.U KDM' D x Y n := by
  unfold Sp80056aSecond.dhStatic; scheme Sp80056a.dhStatic.U, Z_C0e2s

theorem dhStatic_V (d) (N : Option Bits) : derived (dhStatic (up D) (terms d (ffcMethod m) fun Z E => KDM' (E U) Z) V (view ⟨x, y⟩ j n Y c N)) =
    Sp80056a.dhStatic.V KDM' D x Y N := by
  cases N
  · rfl
  · unfold Sp80056aSecond.dhStatic; scheme Sp80056a.dhStatic.V, Z_C0e2s

end

section
variable {K : Fq} (D : Domain K) (m : Sp80056a.ECC.Method D) (x : Sec1.Interval D.n) (k : Sp80056a.ECC.KeyPair D)
  (Y y : K × K) (t : Option (Option (ℕ × ℕ))) (j : Pair (ecc D)) (c : Option (ecc D).Candidate)

theorem fullUnified (d) : derived (fullUnified D (terms d (eccMethod m) fun Z _ => KDM Z) A (view ⟨x, y⟩ ⟨k.d, k.Q⟩ n Y (t.map candidate) n')) =
    Sp80056a.fullUnified KDM D m x Y k t := by
  unfold Sp80056aSecond.fullUnified; scheme Sp80056a.fullUnified, Z_C2e2s_DH

theorem fullMQV (d) : derived (fullMQV D (terms d (eccMethod m) fun Z _ => KDM Z) A (view ⟨x, y⟩ ⟨k.d, k.Q⟩ n Y (t.map candidate) n')) =
    Sp80056a.fullMQV KDM D m x Y k t := by
  unfold Sp80056aSecond.fullMQV; scheme Sp80056a.fullMQV, Z_C2e2s_MQV

theorem ephemeralUnified (d) : derived (ephemeralUnified D (terms d (eccMethod m) fun Z _ => KDM Z) A (view j ⟨k.d, k.Q⟩ n y (t.map candidate) n')) =
    Sp80056a.ephemeralUnified KDM D m k t := by
  unfold Sp80056aSecond.ephemeralUnified; scheme Sp80056a.ephemeralUnified, Z_C2e0s

theorem onePassUnified_U (d) : derived (onePassUnified D (terms d (eccMethod m) fun Z _ => KDM Z) U (view ⟨x, y⟩ ⟨k.d, k.Q⟩ n Y c n')) =
    Sp80056a.onePassUnified.U KDM D x Y k := by
  unfold Sp80056aSecond.onePassUnified; scheme Sp80056a.onePassUnified.U, Z_C1e2s_DH_U

theorem onePassUnified_V (d) : derived (onePassUnified D (terms d (eccMethod m) fun Z _ => KDM Z) V (view ⟨x, y⟩ j n Y (t.map candidate) n')) =
    Sp80056a.onePassUnified.V KDM D m x Y t := by
  unfold Sp80056aSecond.onePassUnified; scheme Sp80056a.onePassUnified.V, Z_C1e2s_DH_V

theorem onePassMQV_U (d) : derived (onePassMQV D (terms d (eccMethod m) fun Z _ => KDM Z) U (view ⟨x, y⟩ ⟨k.d, k.Q⟩ n Y c n')) =
    Sp80056a.onePassMQV.U KDM D x Y k := by
  unfold Sp80056aSecond.onePassMQV; scheme Sp80056a.onePassMQV.U, Z_C1e2s_MQV_U

theorem onePassMQV_V (d) : derived (onePassMQV D (terms d (eccMethod m) fun Z _ => KDM Z) V (view ⟨k.d, k.Q⟩ j n Y (t.map candidate) n')) =
    Sp80056a.onePassMQV.V KDM D m k Y t := by
  unfold Sp80056aSecond.onePassMQV; scheme Sp80056a.onePassMQV.V, Z_C1e2s_MQV_V

theorem onePassDH_U (d) : derived (onePassDH D (terms d (eccMethod m) fun Z _ => KDM Z) U (view j ⟨k.d, k.Q⟩ n Y c n')) =
    Sp80056a.onePassDH.U KDM D Y k := by
  unfold Sp80056aSecond.onePassDH; scheme Sp80056a.onePassDH.U, Z_C1e1s_U

theorem onePassDH_V (d) : derived (onePassDH D (terms d (eccMethod m) fun Z _ => KDM Z) V (view ⟨x, y⟩ j n Y (t.map candidate) n')) =
    Sp80056a.onePassDH.V KDM D m x t := by
  unfold Sp80056aSecond.onePassDH; scheme Sp80056a.onePassDH.V, Z_C1e1s_V

theorem staticUnified_U (d) : derived (staticUnified D (terms d (eccMethod m) fun Z E => KDM' (E U) Z) U (view ⟨x, y⟩ j n Y c n')) =
    Sp80056a.staticUnified.U KDM' D x Y n := by
  unfold Sp80056aSecond.staticUnified; scheme Sp80056a.staticUnified.U, Z_C0e2s

theorem staticUnified_V (d) (N : Option Bits) : derived (staticUnified D (terms d (eccMethod m) fun Z E => KDM' (E U) Z) V (view ⟨x, y⟩ j n Y c N)) =
    Sp80056a.staticUnified.V KDM' D x Y N := by
  cases N
  · rfl
  · unfold Sp80056aSecond.staticUnified; scheme Sp80056a.staticUnified.V, Z_C0e2s

end
end

end Standards.Sp80056aSecond.Agree
