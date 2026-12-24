import VrfRefine.LatticeVrf.Proof.RingStages
/-! # Transformed vectors -/
noncomputable section
namespace VrfRefine.LatticeVrf.Ntt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust lattice_vrf Vrf.Lattice ring.field ring.ntt
open Finset

/-- The value of f at root x. -/
def ev (f : R) (x : ℕ) : Zq := ∑ u : Fin 256, (f u : Zq) * Digest.Transform.root ψ x ^ u.val
theorem ev_add (f g : R) (x) : ev (f + g) x = ev f x + ev g x := by simp [ev, add_mul, sum_add_distrib]
theorem ev_mul (f g : R) (x) : ev (f * g) x = ev f x * ev g x := by
  have := Digest.Transform.eval_mul (Digest.Transform.root_pow ψ_pow x) (Digest.Poly.map (Int.castRingHom Zq) f)
    (Digest.Poly.map (Int.castRingHom Zq) g)
  rwa [← map_mul] at this
theorem ev_sum (n : ℕ) (f : ℕ → R) (x) : ev (∑ l ∈ range n, f l) x = ∑ l ∈ range n, ev (f l) x := by
  induction n with
  | zero => simp [ev]
  | succ n ih => rw [sum_range_succ, sum_range_succ, ev_add, ih]
theorem fwd_ev (k : Zq) (f : R) {x : ℕ} (hx : x < 256) : fwd ψ (fun u => k * at' f u) 8 x = k * ev f x := by
  rw [fwd_eight ψ_pow _ hx, ev, mul_sum]
  exact sum_congr rfl fun u _ => by rw [at', dif_pos u.isLt, mul_assoc]
/-- The inverse of 256. -/
def κ : Zq := 280374796615681
theorem poly_spec (a : Values) (f : R) (ha : Reps (4 * (281474305622017 : ℤ)) a fun x => κ * ev f x) :
    coefficients a ⦃ r => In 0 (qq - 1) r ∧ poly r = coef (· % qq) f ⦄ := by
  refine spec_mono (coefficients_spec a (ha.mono le_rfl fun x hx => (fwd_ev κ f hx).symm)) fun r h =>
    ⟨fun n hn => ⟨(h n hn).1, Int.le_sub_one_of_lt (h n hn).2.1⟩, ?_⟩
  ext u
  obtain ⟨a, b, c⟩ := h u u.isLt
  rw [← mul_assoc, show 256 * κ = 1 by decide +kernel, one_mul, at', dif_pos u.isLt, ZMod.intCast_eq_intCast_iff'] at c
  exact (Int.emod_eq_of_lt a b).symm.trans c

structure Shape (s : Spectra) (n : ℕ) : Prop where
  (rank : s.rank.val = n) (length : s.tiles.val.length = n * 64) (small : n ≤ 40)
/-- Element l of s holds the values w. -/
def Holds (s : Spectra) (n l : ℕ) (w : ℕ → Zq) : Prop := ∀ g < 64, ∀ k < 4, Rep (18 * (281474305622017 : ℤ)) s.tiles.val[g * n + l]!.val[k]! (w (g * 4 + k))
def IsSpectra (s : Spectra) (n : ℕ) (F : ℕ → ℕ → Zq) : Prop := Shape s n ∧ ∀ l < n, Holds s n l (F l)
theorem place_lt {g n l : ℕ} (hg : g < 64) (hl : l < n) : g * n + l < n * 64 := by nlinarith
theorem place_eq {g g' n l l' : ℕ} (hl : l < n) (hl' : l' < n) (h : g * n + l = g' * n + l') : g = g' ∧ l = l' := by
  have : g = g' := by
    rcases lt_trichotomy g g' with c | c | c
    · nlinarith
    · exact c
    · nlinarith
  subst this; omega
theorem groups_spec : GROUPS ⦃ r => r.val = 64 ⦄ := by
  unfold GROUPS ring.DEGREE LANES
  step as ⟨r, er⟩
  exact er

theorem zero_spec (n : Usize) (h : n.val ≤ 40) : Spectra.zero n ⦃ s => Shape s n.val ⦄ := by
  unfold Spectra.zero
  step with groups_spec as ⟨i, ei⟩
  step as ⟨j, ej⟩
  step with alloc.vec.from_elem_spec as ⟨v, ev, _⟩
  · rfl
  exact ⟨rfl, by simp [ev, ej, ei], h⟩

theorem set_spec (s : Spectra) {n} (hs : Shape s n) (l : Usize) (hl : l.val < n) (a : Values) {w} (ha : Reps (2 * (281474305622017 : ℤ)) a w) :
    s.set l a ⦃ r => Shape r n ∧ Holds r n l.val (fwd ψ w 8) ∧ ∀ l' < n, l' ≠ l.val → ∀ w', Holds s n l' w' → Holds r n l' w' ⦄ := by
  have := hs.small
  unfold Spectra.set Spectra.set_loop0
  apply spec_bind (forward_spec a ha); intro v hv
  step with groups_spec as ⟨m, em⟩
  refine index_loop _ (fun j r => Shape r n ∧ (∀ g < j, ∀ k < 4, Rep (18 * (281474305622017 : ℤ)) r.tiles.val[g * n + l.val]!.val[k]! (fwd ψ w 8 (g * 4 + k))) ∧
    ∀ l' < n, l' ≠ l.val → ∀ w', Holds s n l' w' → Holds r n l' w') _ _ _ _ (by simp) ⟨hs, by simp, fun _ _ _ _ h => h⟩ ?_ ?_
  · rintro g it it' r hg e ⟨h0, h1, h2⟩
    simp only [Spectra.set_loop0.body, e, bind_tc_ok]
    have : Spectra.set_loop0_loop0 ⟨0#usize, LANES⟩ v g (Array.repeat 4#usize Fq.ZERO) ⦃ t => ∀ k < 4, t.val[k]! = v.val[g.val * 4 + k]! ⦄ := by
      unfold Spectra.set_loop0_loop0 LANES
      refine spec_mono (fill_loop _ (fun k (t : I64) => t = v.val[g.val * 4 + k]!) _ _ _ (by simp) (by simp) ?_ ?_)
        fun r h x hx => h.1 x (by simp) hx
      · intro i it it' y _ hi e _ _
        simp only [Spectra.set_loop0_loop0.body, e, bind_tc_ok, LANES]
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step with aread as ⟨f, ef⟩
        step as ⟨r, er⟩
        rw [er, ef, e2, e1]
      · intro it it' y e
        simp [Spectra.set_loop0_loop0.body, e]
    step with this as ⟨t, ht⟩
    have p := place_lt (em ▸ hg) hl
    have := h0.rank
    have := h0.length
    have : g.val * r.rank.val ≤ 64 * 40 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    rw [ei, h0.rank] at e1
    step with vwrite as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, ⟨h0.rank, by simp [eb, h0.length], h0.small⟩, fun g' hg' k hk => ?_, fun l' hl' c w' h g' hg' k hk => ?_⟩
    · simp only [eb]
      rw [lset _ _ _ _ (by omega), e1]
      split_ifs with c
      · rw [(place_eq hl hl c).1, ht k hk]; exact hv _ (by omega)
      · exact h1 g' (by by_contra; exact c (by rw [show g' = g.val by omega])) k hk
    · simp only [eb]
      rw [lset _ _ _ _ (by omega), e1, if_neg fun d => c (place_eq hl' hl d).2]
      exact h2 l' hl' c w' h g' hg' k hk
  · rintro it it' r e h
    simp only [Spectra.set_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h.1, fun g hg => h.2.1 g (by omega), h.2.2⟩

theorem at_poly {ty} (a : Elt ty) {x : ℕ} (hx : x < 256) : at' (poly a) x = a.val[x]!.val := by rw [at', dif_pos hx]; rfl
theorem Holds.congr {s n l w w'} (h : Holds s n l w) (e : ∀ x < 256, w x = w' x) : Holds s n l w' :=
  fun g hg k hk => e _ (show g * 4 + k < 256 by omega) ▸ h g hg k hk

theorem of_vector_spec (v : Slice Poly) (h : v.val.length ≤ 40) :
    Spectra.of_vector v ⦃ s => IsSpectra s v.val.length fun l => ev (poly v.val[l]!) ⦄ := by
  unfold Spectra.of_vector Spectra.of_vector_loop0
  apply spec_bind (zero_spec _ (by simpa using h)); intro s hs
  refine index_loop _ (fun j r => Shape r v.val.length ∧ ∀ l < j, Holds r v.val.length l (ev (poly v.val[l]!))) _ _ _ _ (by simp)
    ⟨by simpa using hs, by simp⟩ ?_ ?_
  · rintro l it it' r hl e ⟨h0, h1⟩
    have hl : l.val < v.val.length := by simpa using hl
    simp only [Spectra.of_vector_loop0.body, e, bind_tc_ok]
    have : Spectra.of_vector_loop0_loop0 ⟨0#usize, ring.DEGREE⟩ v l (Array.repeat 256#usize Fq.ZERO) ⦃ a =>
        Reps (2 * (281474305622017 : ℤ)) a fun x => 1 * at' (poly v.val[l.val]!) x ⦄ := by
      unfold Spectra.of_vector_loop0_loop0 ring.DEGREE
      refine spec_mono (fill_loop _ (fun x (t : I64) => Rep (2 * (281474305622017 : ℤ)) t (1 * at' (poly v.val[l.val]!) x)) _ _ _ (by simp) (by simp) ?_ ?_)
        fun r h x hx => h.1 x (by simp) hx
      · intro i it it' y _ hi e _ _
        simp only [Spectra.of_vector_loop0_loop0.body, e, bind_tc_ok, Fq.new]
        step with sread as ⟨a, ea⟩
        step with aread as ⟨f, ef⟩
        step with IScalar.cast_inBounds_spec as ⟨f1, e1⟩
        step as ⟨r, er⟩
        exact ⟨f1, ⟨by scalar_tac, by scalar_tac, by rw [one_mul, at_poly _ hi, e1, ef, ea]⟩, by rw [er]⟩
      · intro it it' y e
        simp [Spectra.of_vector_loop0_loop0.body, e]
    apply spec_bind this; intro a ha
    apply spec_bind (set_spec r h0 l hl a ha); rintro r' ⟨a0, a1, a2⟩
    refine (spec_ok _).2 ⟨_, rfl, a0, fun l' hl' => ?_⟩
    by_cases c : l' = l.val
    · exact c ▸ a1.congr fun x hx => by rw [fwd_ev _ _ hx, one_mul]
    · exact a2 l' (by omega) c _ (h1 l' (by omega))
  · rintro it it' r e h
    simp only [Spectra.of_vector_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [IsSpectra] using h⟩

theorem of_row_spec (v : Slice Res) (h : v.val.length ≤ 40) :
    Spectra.of_row v ⦃ s => IsSpectra s v.val.length fun l x => κ * ev (poly v.val[l]!) x ⦄ := by
  unfold Spectra.of_row Spectra.of_row_loop0
  apply spec_bind (zero_spec _ (by simpa using h)); intro s hs
  refine index_loop _ (fun j r => Shape r v.val.length ∧ ∀ l < j, Holds r v.val.length l fun x => κ * ev (poly v.val[l]!) x) _ _ _ _
    (by simp) ⟨by simpa using hs, by simp⟩ ?_ ?_
  · rintro l it it' r hl e ⟨h0, h1⟩
    have hl : l.val < v.val.length := by simpa using hl
    simp only [Spectra.of_row_loop0.body, e, bind_tc_ok]
    have : Spectra.of_row_loop0_loop0 ⟨0#usize, ring.DEGREE⟩ v l (Array.repeat 256#usize Fq.ZERO) ⦃ a =>
        Reps (2 * (281474305622017 : ℤ)) a fun x => κ * at' (poly v.val[l.val]!) x ⦄ := by
      unfold Spectra.of_row_loop0_loop0 ring.DEGREE
      refine spec_mono (fill_loop _ (fun x (t : I64) => Rep (2 * (281474305622017 : ℤ)) t (κ * at' (poly v.val[l.val]!) x)) _ _ _ (by simp) (by simp) ?_ ?_)
        fun r h x hx => h.1 x (by simp) hx
      · intro i it it' y _ hi e _ _
        simp only [Spectra.of_row_loop0_loop0.body, e, bind_tc_ok, Fq.new, Spectra.of_row.SCALE, INVERSE_DEGREE]
        step with sread as ⟨a, ea⟩
        step with aread as ⟨f, ef⟩
        step with const_spec as ⟨c, hc⟩
        apply spec_bind (mul_spec f c hc); intro f1 h1
        step as ⟨r, er⟩
        refine ⟨f1, ?_, by rw [er]⟩
        rw [at_poly _ hi, ← ea, ← ef, mul_comm κ]; exact h1
      · intro it it' y e
        simp [Spectra.of_row_loop0_loop0.body, e]
    apply spec_bind this; intro a ha
    apply spec_bind (set_spec r h0 l hl a ha); rintro r' ⟨a0, a1, a2⟩
    refine (spec_ok _).2 ⟨_, rfl, a0, fun l' hl' => ?_⟩
    by_cases c : l' = l.val
    · exact c ▸ a1.congr fun x hx => fwd_ev _ _ hx
    · exact a2 l' (by omega) c _ (h1 l' (by omega))
  · rintro it it' r e h
    simp only [Spectra.of_row_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [IsSpectra] using h⟩
end VrfRefine.LatticeVrf.Ntt
