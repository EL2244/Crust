import Vrf.Lattice.Proof.Smooth.Rows
/-! # Lemma 8 from the clashes of Lemma 7 -/
noncomputable section
namespace Vrf.Lattice.Smoothing
open Classical Common Vrf.Leftover Vrf.Lattice.Unpred Vrf.Streams Vrf.Lattice.Streams Vrf.Math Vrf.Math.Negacyclic
open scoped ENNReal

/-- What the proof uses of the parameters, for clashes of chance 2^-e and a distance of 2^-s. -/
structure Slack (P : Params) (e s : ℕ) : Prop where
  (long : Long P) (scalars : P.m ≤ 256) (input : 256 * P.n6 ≤ room P.stream 0 P.Q) (short : 2 * s + 3 ≤ 3000)
  (one : P.L1.logq * P.L1.ℓ * 2 + (2 * s + 1) ≤ e) (two : P.L2.logq * P.L2.ℓ * 2 + (2 * s + 1) ≤ e)
  (prime : P.q * 2 ^ (2 * s + 1) ≤ 2 ^ e) (value : P.logQ + 2 * s ≤ e)

theorem scaled {N e s : ℕ} (h : N * 2 ^ s ≤ 2 ^ e) : (N : ℝ≥0∞) * 2⁻¹ ^ e ≤ 2⁻¹ ^ s := by
  have : (N : ℝ≥0∞) * 2 ^ s ≤ 2 ^ e := by exact_mod_cast h
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm, ← div_eq_mul_inv]
  exact (ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))).2 this
theorem room_le {N e s : ℕ} {η : ℝ≥0∞} (h : N * 2 ^ (2 * s + 1) ≤ 2 ^ e) (hs : 2 * s + 3 ≤ 3000) (hη : η ≤ 2⁻¹ ^ 3000) :
    (N : ℝ≥0∞) * 2⁻¹ ^ e + 4 * η ≤ 2⁻¹ ^ (2 * s) := by
  have : 4 * η ≤ 2⁻¹ ^ (2 * s + 1) := (mul_le_mul' (Nat.cast_ofNat (n := 4)).ge hη).trans (scaled (by
    rw [mul_comm, show 4 = 2 ^ 2 from rfl, ← pow_add]; exact Nat.pow_le_pow_right two_pos hs))
  refine (add_le_add (scaled h) this).trans_eq ?_
  rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
theorem card_places (M : Masked) {e s : ℕ} (h : M.logq * M.ℓ * 2 + s ≤ e) :
    Fintype.card (Fin 2 → Fin M.ℓ → ZMod M.q) * 2 ^ s ≤ 2 ^ e := by
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
  rw [Masked.q, ← pow_mul, ← pow_mul, ← pow_add, ← mul_assoc]
  exact Nat.pow_le_pow_right two_pos h
instance (M : Masked) : Pow2 M.q := ⟨_, rfl⟩

section
variable {P : Params} {K K' : Head P} (y : State P) (c : R)
theorem first_congr (h : K.K1 = K'.K1) : y.first K = y.first K' := by simp only [State.first, h]
theorem stretch_congr (h : K.K1 = K'.K1) (h' : K.K2 = K'.K2) : y.stretch K = y.stretch K' := by simp only [State.stretch, stretch, h, h']
theorem fan3_congr (h1 : K.K1 = K'.K1) (h2 : K.K2 = K'.K2) (h3 : K.K3 = K'.K3) : fan3 K c (y.stretch K) = fan3 K' c (y.stretch K') := by
  rw [fan3, fan3, stretch_congr y h1 h2, h3]
theorem fan4_congr (h1 : K.K1 = K'.K1) (h2 : K.K2 = K'.K2) (h3 : K.K3 = K'.K3) (h4 : K.K4 = K'.K4) :
    fan4 K c (y.stretch K) = fan4 K' c (y.stretch K') := by rw [fan4, fan4, fan3_congr y c h1 h2 h3, h4]
theorem fan5_congr (h1 : K.K1 = K'.K1) (h2 : K.K2 = K'.K2) (h3 : K.K3 = K'.K3) (h4 : K.K4 = K'.K4) (h5 : K.K5 = K'.K5) :
    fan5 K c (y.stretch K) = fan5 K' c (y.stretch K') := by rw [fan5, fan5, fan4_congr y c h1 h2 h3 h4, h5]
theorem k1 {A A' : Shared P} (S : Secrets P) (h : A.A1 = A'.A1) : (Head.make A S).K1 = (Head.make A' S).K1 := by
  simp only [Head.make, h]
theorem k2 {A A' : Shared P} (S : Secrets P) (h : A.A2 = A'.A2) : (Head.make A S).K2 = (Head.make A' S).K2 := by
  simp only [Head.make, h]
theorem k3 {A A' : Shared P} (S : Secrets P) (h : A.A3 = A'.A3) : (Head.make A S).K3 = (Head.make A' S).K3 := by
  simp only [Head.make, h]
theorem k4 {A A' : Shared P} (S : Secrets P) (h : A.A4 = A'.A4) : (Head.make A S).K4 = (Head.make A' S).K4 := by
  simp only [Head.make, h]
theorem k5 {A A' : Shared P} (S : Secrets P) (h : A.A5 = A'.A5) : (Head.make A S).K5 = (Head.make A' S).K5 := by
  simp only [Head.make, h]
theorem keep4 (S : Secrets P) (A : Shared P) (M j) : fan3 (.make {A with A4 := M} S) c (y.stretch (.make {A with A4 := M} S)) j =
    fan3 (.make A S) c (y.stretch (.make A S)) j := by
  rw [fan3_congr (K := .make {A with A4 := M} S) (K' := .make A S) y c (k1 S rfl) (k2 S rfl) (k3 S rfl)]
theorem keep5 (S : Secrets P) (A : Shared P) (M j) : fan4 (.make {A with A5 := M} S) c (y.stretch (.make {A with A5 := M} S)) j =
    fan4 (.make A S) c (y.stretch (.make A S)) j := by
  rw [fan4_congr (K := .make {A with A5 := M} S) (K' := .make A S) y c (k1 S rfl) (k2 S rfl) (k3 S rfl) (k4 S rfl)]
theorem keep6 (S : Secrets P) (A : Shared P) (M j) : fan5 (.make {A with A6 := M} S) c (y.stretch (.make {A with A6 := M} S)) j =
    fan5 (.make A S) c (y.stretch (.make A S)) j := by
  rw [fan5_congr (K := .make {A with A6 := M} S) (K' := .make A S) y c (k1 S rfl) (k2 S rfl) (k3 S rfl) (k4 S rfl) (k5 S rfl)]
end
theorem cast_layer {q r n n' : ℕ} [NeZero q] {K : Layer r n n'} {D : Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q)} (h : K.A = liftMat D)
    (c : R) (z z' : Vec n') (a i k) : ((K.phase c z a i k : ℤ) : ZMod q) - (K.phase c z' a i k : ℤ) = row (D a i) (z - z') k := by
  obtain ⟨t, A⟩ := K; obtain rfl : A = _ := h; exact cast_phase ..

variable {P : Params} {e s : ℕ} (h : Slack P e s) (c : Fin P.T → ℤ) {r n n' : ℕ} {others : Lattice.Drawn P → Lattice.Drawn P}
  {put : Lattice.Drawn P → Mat r n n' → Lattice.Drawn P} (K : Lattice.Drawn P → Layer r n n') (v : Lattice.Drawn P → State P → Vec n')
include h
/-- One coefficient of a phase modulo the prime. -/
theorem later [NeZero P.q] (anew : Anew (drawnLaw P) (matLaw P.stream P.q r n n') put) (use : (0, P.q, 256 * n' * n * r) ∈ uses P)
    (ho : ∀ u a, others (put u a) = others u) (hK : ∀ u A, (K (put u A)).A = A) (hv : ∀ u A y, v (put u A) y = v u y)
    (bad : mean (drawnLaw P) (fun u => clash (withC P c) 1 fun y y' => Stuck P (v u y) (v u y')) ≤ 2⁻¹ ^ e) (c' : R) (a i k) :
    Blurred ⊤ s c others (fun _ => ()) fun u y => (((K u).phase c' (v u y) a i k % P.q : ℤ) : ZMod P.q) :=
  core ⊤ anew liftMat (near_mat ..) ho (anew_none _) (fun _ _ => rfl) _ (fun _ _ _ _ _ => .rfl) bad _
    (fun u y y' b => ⟨fun D => row (D a i) (v u y - v u y') k, fun _ _ => by simp [row_add],
      fun g _ => reach_one (not_not.1 b) a i k g, fun D => by simp only [hv, ZMod.intCast_mod, cast_layer (hK u _)]⟩)
    (room_le (by simpa using h.prime) h.short (Streams.Main.sets.2 P h.long _ use))
/-- Two places of layer 1 or 2. -/
theorem early (M : Masked) {put : Lattice.Drawn P → Mat M.ℓ n n' → Lattice.Drawn P} (K : Lattice.Drawn P → Layer M.ℓ n n')
    (anew : Anew (drawnLaw P) (matLaw P.stream M.q M.ℓ n n') put) (use : (0, M.q, 256 * n' * n * M.ℓ) ∈ uses P)
    (size : M.logq * M.ℓ * 2 + (2 * s + 1) ≤ e)
    (ho : ∀ u a, others (put u a) = others u) (hK : ∀ u A, (K (put u A)).A = A) (hv : ∀ u A y, v (put u A) y = v u y)
    {W : Type} {ω : PMF W} {put' : State P → W → State P} (anew' : Anew (withC P c) ω put') {side : State P → W}
    (hs : ∀ y w, side (put' y w) = w) (hw : ∀ u y w, v u (put' y w) = v u y)
    (bad : mean (drawnLaw P) (fun u => clash (withC P c) 1 fun y y' => Agree4 (v u y) (v u y')) ≤ 2⁻¹ ^ e) (c' : R)
    (π : Fin 2 → Fin n × Fin 256) (hπ : π.Injective) :
    Blurred (multiples 4 _) s c others side fun u y => atPlaces M.q π ((K u).phase c' (v u y)) :=
  core (M := Fin M.ℓ → Fin n → Fin n' → Digest.Poly 256 (ZMod M.q)) _ anew liftMat (near_mat _ M.q _ _ _) ho anew' hs _ (fun _ _ _ _ _ => by rw [hw, hw]) bad _
    (fun u y y' b => ⟨fun D t d => row (D d (π t).1) (v u y - v u y') (π t).2, fun _ _ => by funext t d; simp [row_add],
      reach_places (q := M.q) b hπ, fun D => funext fun t => funext fun d => by simp only [hv, atPlaces, Pi.sub_apply, cast_layer (hK u _)]⟩)
    (room_le (card_places M size) h.short (Streams.Main.sets.2 P h.long (0, M.q, 256 * n' * n * M.ℓ) use))
/-- One scalar of Dot. -/
theorem scalar (v : Lattice.Drawn P → State P → Vec P.n6) (hv : ∀ u b y, v (u.1, u.2.1, b) y = v u y)
    (bad : mean (drawnLaw P) (fun u => clash (withC P c) 1 fun y y' => Agree4 (v u y) (v u y')) ≤ 2⁻¹ ^ e) (i : Fin P.m) :
    Blurred (multiples 2 _) s c (fun u => (u.1, u.2.1, 0)) (fun _ => ()) fun u y => (Lattice.dot P u.2.2 (v u y) i : ZMod P.Q) := by
  have hi : i.val < 256 := i.2.trans_le h.scalars
  have size : (Fintype.card (ZMod P.Q) : ℝ≥0∞) * 2⁻¹ ^ e + 4 * 0 ≤ 2⁻¹ ^ (2 * s) := by
    rw [mul_zero, add_zero]; exact scaled (by rw [ZMod.card, Params.Q, ← pow_add]; exact Nat.pow_le_pow_right two_pos h.value)
  refine core (M := Fin P.n6 → Digest.Poly 256 (ZMod P.Q)) _ anew_input liftVec (near_vec _ P.logQ _ h.input) (fun _ _ => rfl)
    (anew_none _) (fun _ _ => rfl) _ (fun _ _ _ _ _ => .rfl) bad _ (fun u y y' b => ⟨fun D => row D (v u y - v u y') ⟨i, hi⟩,
      fun _ _ => by simp [row_add], reach_scalar (e := P.logQ) b _, fun D => ?_⟩) size
  simp only [hv, Lattice.dot, at', hi, dif_pos, ZMod.intCast_mod, cast_row]

omit h in
theorem fanPhase_eq (q τ : ℕ) (K : Layer r n n') (c : R) (z : ℕ → Vec n') (j a i k) :
    fanPhase q τ K c z j a i k = K.phase (strided τ j c) (z j) a i k % q := (rfl)
omit h in
theorem bindPhase_eq (K : Binding P) (c : ℤ) (z i k) : bindPhase K c z i k = K.phase c z 0 i k % P.q := (rfl)
omit h in
theorem first_mask (K : Head P) (y : State P) (w) : State.first (y.1, y.2.1, y.2.2.1, w) K = y.first K := by
  obtain ⟨c, z, m, m'⟩ := y; unfold State.first; dsimp only

variable [NeZero P.q] (redraw : Redraw) (C : Clashes P (2⁻¹ ^ e)) (S : Secrets P)
include redraw C
theorem layer1 (π) (hπ : π.Injective) : Blurred (multiples 4 _) s c (fun u => ({u.1 with A1 := 0}, u.2)) (·.2.2) fun u y =>
    atPlaces P.L1.q π ((Head.make u.1 S).K1.phase (low c) y.2.1) :=
  let ⟨_, hω⟩ := anew_masks (P := P) c
  early h c (fun _ y => y.2.1) P.L1 (fun u => (Head.make u.1 S).K1) (anew_shared (redraw P).1) (by simp [uses]) h.one (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) hω (fun _ _ => rfl) (fun _ _ _ => rfl) (by rw [mean_const]; exact C.one c) _ π hπ
theorem layer2 (π) (hπ : π.Injective) : Blurred (multiples 4 _) s c (fun u => ({u.1 with A2 := 0}, u.2)) (·.2.2.2) fun u y =>
    atPlaces P.L2.q π ((Head.make u.1 S).K2.phase (low c) (y.first (.make u.1 S))) :=
  let ⟨_, hω⟩ := anew_mask (P := P) c
  early h c (fun u y => y.first (.make u.1 S)) P.L2 (fun u => (Head.make u.1 S).K2) (anew_shared (redraw P).2.1) (by simp [uses]) h.two
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ y => first_congr y (k1 S rfl)) hω (fun _ _ => rfl) (fun _ _ _ => first_mask ..)
    ((mean_pairs S c fun K y y' => Agree4 (y.first K) (y'.first K)).trans_le (C.two S c)) _ π hπ
theorem layer3 (a i k) : Blurred ⊤ s c (fun u => ({u.1 with A3 := 0}, u.2)) (fun _ => ()) fun u y =>
    (fanPhase P.q 1 (Head.make u.1 S).K3 (low c) (fun _ => y.stretch (.make u.1 S)) 0 a i k : ZMod P.q) := by
  simp only [fanPhase_eq]
  exact later h c (fun u => (Head.make u.1 S).K3) (fun u y => y.stretch (.make u.1 S)) (anew_shared (redraw P).2.2.1) (by simp [uses])
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ y => stretch_congr y (k1 S rfl) (k2 S rfl))
    ((mean_pairs S c fun K y y' => Stuck P (y.stretch K) (y'.stretch K)).trans_le (C.three S c)) _ a i k
theorem layer4 (j : ℕ) (hj : j < 4) (a i k) : Blurred ⊤ s c (fun u => ({u.1 with A4 := 0}, u.2)) (fun _ => ()) fun u y =>
    (fanPhase P.q 4 (Head.make u.1 S).K4 (low c) (fan3 (.make u.1 S) (low c) (y.stretch (.make u.1 S))) j a i k : ZMod P.q) := by
  simp only [fanPhase_eq]
  exact later h c (fun u => (Head.make u.1 S).K4) (fun u y => fan3 (.make u.1 S) (low c) (y.stretch (.make u.1 S)) j)
    (anew_shared (redraw P).2.2.2.1) (by simp [uses]) (fun _ _ => rfl) (fun _ _ => rfl) (fun u M y => keep4 y (low c) S u.1 M j)
    ((mean_pairs S c fun K y y' => Stuck P (fan3 K (low c) (y.stretch K) j) (fan3 K (low c) (y'.stretch K) j)).trans_le (C.four S c j hj)) _ a i k
theorem layer5 (j : ℕ) (hj : j < 16) (a i k) : Blurred ⊤ s c (fun u => ({u.1 with A5 := 0}, u.2)) (fun _ => ()) fun u y =>
    (fanPhase P.q 16 (Head.make u.1 S).K5 (low c) (fan4 (.make u.1 S) (low c) (y.stretch (.make u.1 S))) j a i k : ZMod P.q) := by
  simp only [fanPhase_eq]
  exact later h c (fun u => (Head.make u.1 S).K5) (fun u y => fan4 (.make u.1 S) (low c) (y.stretch (.make u.1 S)) j)
    (anew_shared (redraw P).2.2.2.2.1) (by simp [uses]) (fun _ _ => rfl) (fun _ _ => rfl) (fun u M y => keep5 y (low c) S u.1 M j)
    ((mean_pairs S c fun K y y' => Stuck P (fan4 K (low c) (y.stretch K) j) (fan4 K (low c) (y'.stretch K) j)).trans_le (C.five S c j hj)) _ a i k
theorem layer6 (j : ℕ) (hj : j < 64) (a i k) : Blurred ⊤ s c (fun u => ({u.1 with A6 := 0}, u.2)) (fun _ => ()) fun u y =>
    (fanPhase P.q 64 (Head.make u.1 S).K6 (low c) (fan5 (.make u.1 S) (low c) (y.stretch (.make u.1 S))) j a i k : ZMod P.q) := by
  simp only [fanPhase_eq]
  exact later h c (fun u => (Head.make u.1 S).K6) (fun u y => fan5 (.make u.1 S) (low c) (y.stretch (.make u.1 S)) j)
    (anew_shared (redraw P).2.2.2.2.2) (by simp [uses]) (fun _ _ => rfl) (fun _ _ => rfl) (fun u M y => keep6 y (low c) S u.1 M j)
    ((mean_pairs S c fun K y y' => Stuck P (fan5 K (low c) (y.stretch K) j) (fan5 K (low c) (y'.stretch K) j)).trans_le (C.six S c j hj)) _ a i k
omit redraw in
theorem layer7 (j : Fin P.T) (i k) : Blurred ⊤ s c (fun u => (u.1, 0, u.2.2)) (fun _ => ()) fun u y =>
    (bindPhase (.make u.2.1 S) (c j) (y.expand (.make u.1 S) j) i k : ZMod P.q) := by
  simp only [bindPhase_eq]
  exact later h c (fun u => Binding.make u.2.1 S) (fun u y => y.expand (.make u.1 S) j) anew_binding (by simp [uses])
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    ((mean_pairs S c fun K y y' => Stuck P (y.expand K j) (y'.expand K j)).trans_le (C.bind S c j j.2)) _ 0 i k
theorem smooth_of : Smooth P s := fun S c =>
  ⟨layer1 h c redraw C S, layer2 h c redraw C S, layer3 h c redraw C S, layer4 h c redraw C S, layer5 h c redraw C S, layer6 h c redraw C S,
    layer7 h c C S, fun j => scalar h c (fun u y => y.expand (.make u.1 S) j) (fun _ _ _ => rfl)
      ((mean_pairs S c fun K y y' => Agree4 (y.expand K j) (y'.expand K j)).trans_le (C.dot S c j j.2))⟩
end Vrf.Lattice.Smoothing
