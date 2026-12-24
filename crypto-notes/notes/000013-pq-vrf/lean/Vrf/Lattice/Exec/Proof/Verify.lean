import Vrf.Lattice.Exec.Proof.Keys
/-! # Expansion, evaluation and verification -/
namespace Vrf.Lattice.Exec
open Common
variable {P : Params} {H : Hash} {g : Bytes → P.Stream}

theorem ofFnM_eq {σ α β : Type} (e : α → β) (n : ℕ) (f : Fin n → StateM σ α) :
    (fun v (i : Fin n) => e v[i]) <$> Vector.ofFnM f = inOrder n fun i => e <$> f i := by
  induction n with
  | zero => rw [Vector.ofFnM_zero, LawfulApplicative.map_pure, inOrder]; exact congrArg pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [Vector.ofFnM_succ', inOrder, ← ih]
    simp only [_root_.map_bind, bind_map_left, LawfulApplicative.map_pure]
    refine bind_congr fun a => bind_congr fun v => congrArg pure (funext fun i => ?_)
    cases i using Fin.cases <;> simp
theorem eachStored_eq {σ : Type} (n : ℕ) (f : Fin n → Fin 256 → StateM σ ℤ) : viewV <$> eachStored n f = eachCoef n f := by
  refine (ofFnM_eq viewP n _).trans (congrArg _ (funext fun i => (ofFnM_eq id 256 _).trans ?_))
  simp only [id_map]
theorem hinted_eq (δ : ℕ) {ℓ n : ℕ} : (hinted δ : Cut ℕ ℓ n) = Lattice.hinted δ := by
  funext d W u; exact eachStored_eq ..
theorem hinting_eq (δ : ℕ) {ℓ n : ℕ} (m : Blocks (ℓ + 1) n) : hinting δ m = Lattice.hinting δ m := by
  funext d W u; exact eachStored_eq ..
theorem stored_eq {σ : Type} {ℓ n : ℕ} (cut : Cut σ ℓ n) : stored cut = cut := by
  funext d W u s; simp only [stored, view_tabV]; rfl
theorem stretch_eq {σ : Type} (K : FastHead P) (cut1 : Cut σ P.L1.ℓ P.n1) (cut2 : Cut σ P.L2.ℓ P.n2) (c : R) (z : Vec P.n0) :
    viewV <$> stretch K cut1 cut2 c z = Lattice.stretch K.view cut1 cut2 c z := by
  simp only [stretch, Lattice.stretch, stored_eq, view_phase, view_tabV, _root_.map_bind, LawfulApplicative.map_pure, bind_pure]; rfl

theorem view_mapV {n : ℕ} (v : TV n) (f : ℤ → ℤ) : viewV (v.map (·.map f)) = fun i => coef f (viewV v i) := by
  funext i; ext u; simp [viewV, viewP, coef]
theorem view_mapB {r n : ℕ} (v : TB r n) (f : ℤ → ℤ) : viewB (v.map (·.map (·.map f))) = fun a i => coef f (viewB v a i) := by
  funext a; simp only [viewB, Fin.getElem_fin, Vector.getElem_map, view_mapV]
section
variable (q Δ τ : ℕ) {r n n' : ℕ} (K : Fast r n n') (c : R) (z : ℕ → Vec n')
theorem size_φ : (fanLayer q Δ τ K c z).φ.size = τ := by simp [fanLayer]
theorem view_φ (j : ℕ) (h : j < (fanLayer q Δ τ K c z).φ.size) : viewB (fanLayer q Δ τ K c z).φ[j] = fanPhase q τ K.K c z j := by
  simp only [fanLayer, Array.getElem_ofFn, view_mapB, view_phase]; rfl
theorem gather_eq (hτ : 0 < τ) : gather Δ τ (fanLayer q Δ τ K c z).φ = Lattice.fanLayer q Δ τ K.K c z := by
  funext j i; ext u
  simp only [gather, Digest.Poly.of_apply, Lattice.fanLayer]
  rw [dif_pos (by rw [size_φ]; exact Nat.mod_lt _ hτ), foldl_add, zero_add, view_φ, Digest.Poly.sum_apply]
  simp only [shift_eq]
theorem view_fanLayer (hτ : 0 < τ) : (fanLayer q Δ τ K c z).view = Lattice.fanLayer q Δ τ K.K c z := by
  rw [← gather_eq q Δ τ K c z hτ]
  funext j i; ext u
  simp only [Fanned.view, Digest.Poly.of_apply]
  split
  · simp only [fanLayer, Array.getElem_ofFn, view_tabV]
  · rfl
end
theorem view_f3 (K : FastHead P) (c : R) (z : Vec P.n2) : (fan K c z).f3.view = fan3 K.view c z := view_fanLayer _ _ _ _ _ _ (by decide)
theorem view_f4 (K : FastHead P) (c : R) (z : Vec P.n2) : (fan K c z).f4.view = fan4 K.view c z := by
  rw [fan4, ← view_f3]; exact view_fanLayer _ _ _ _ _ _ (by decide)
theorem view_f5 (K : FastHead P) (c : R) (z : Vec P.n2) : (fan K c z).f5.view = fan5 K.view c z := by
  rw [fan5, ← view_f4]; exact view_fanLayer _ _ _ _ _ _ (by decide)
theorem view_f6 (K : FastHead P) (c : R) (z : Vec P.n2) : (fan K c z).f6.view = Lattice.fan K.view c z := by
  rw [Lattice.fan, ← view_f5]; exact view_fanLayer _ _ _ _ _ _ (by decide)

theorem dot_eq (b : FastInput P) (z : Vec P.n6) (i : Fin P.m) : (dot b z)[i] = Lattice.dot P b.view z i := by
  simp only [dot, Fin.getElem_fin, Vector.getElem_ofFn, view_phase, phase_zero]; rfl
section
variable (K7 : FastBinding P) (b : FastInput P) (claim : Bytes) (c : Fin P.T → ℤ) (z : ℕ → Vec P.n6)
theorem cells_φ (j : Fin P.T) : viewV (cells K7 b claim c z).φ[j] = bindPhase K7.K (c j) (z j) := by
  simp only [cells, Fin.getElem_fin, Vector.getElem_ofFn, view_mapV]
  funext i; rw [bindPhase, ← const_eq, ← view_phase]; rfl
theorem cells_ψ (j : Fin P.T) (i : Fin P.m) : (cells K7 b claim c z).ψ[j][i] = valuePhase b.view claim (c j) (z j) i := by
  simp only [cells, Fin.getElem_fin, Vector.getElem_ofFn, valuePhase, ← dot_eq]
theorem message_eq : (cells K7 b claim c z).message claim = firstMessage K7.K b.view claim c z := by
  have (j : Fin P.T) : (cells K7 b claim c z).ψ[j].toList = List.ofFn (valuePhase b.view claim (c j) (z j)) :=
    List.ext_getElem (by simp) fun i h _ => by
      rw [List.getElem_ofFn, ← cells_ψ K7]; simp
  simp only [Cells.message, firstMessage, bindCells, valueCells, cells_φ, this]
end
theorem fixed_out (hs : Serves P H g) {pk x w o} (h : out (P := P) H pk x w = some o) :
    fixed g (Lattice.out P pk x w) = .pure o.get := by
  rw [Lattice.out, fixed_map, fixed_hash, PMF.pure_bind, out_eq hs h]
theorem evaluate_eq : Evaluate := fun P H g hs k k' ⟨_, hS, _, _, hpk⟩ x o h => by
  simp only [evaluate, Option.bind_eq_bind, Option.bind_eq_some_iff, dot_eq] at h
  obtain ⟨b, hb, h⟩ := h
  rw [Lattice.evaluate, fixed_bind, fixed_hash, PMF.pure_bind, ← hpk, ← hS, ← inputVec_eq hs hb]
  exact fixed_out hs h

theorem decode_eq (F : Tables) (K : FastHead P) (body : Bytes) : let r := decode F K body
    Lattice.decode F K.view body = ((fun j => r.1.1[j], viewV r.1.2.1, viewV r.1.2.2), r.2) := by
  have e := ofFnM_eq id P.T fun _ => (fun s : ℕ => (s : ℤ) - 8) <$> F.c.read
  simp only [id_map] at e
  simp only [Lattice.decode, decode, ← e, ← eachStored_eq, ← stretch_eq, hinted_eq, le_eq, bind_map_left]
  rfl
theorem verify_eq : Verify := fun P H g hs pk x proof o h => by
  simp only [verify, verifyOn, Option.bind_eq_bind, Option.bind_eq_some_iff, keyOk_iff] at h
  obtain ⟨A, hA, h⟩ := h
  unfold Lattice.verify
  by_cases hk : KeyOk P pk
  swap
  · rw [if_neg hk] at h; cases h; exact congrArg _ (if_neg fun a => hk a.1)
  rw [if_pos hk, Option.bind_eq_some_iff] at h
  obtain ⟨k, hr, h⟩ := h
  obtain ⟨hK, h7, rfl⟩ := readPublic_eq hs hr
  unfold verifyWith at h
  by_cases hc : ClaimOk P (proof.drop P.body)
  swap
  · rw [if_neg hc] at h; cases h; exact congrArg _ (if_neg fun a => hc a.2)
  simp only [if_pos hc] at h
  simp only [if_pos (And.intro hk hc), fixed_bind, fixed_shared hs hA, PMF.pure_bind, ← hK, decode_eq]
  split at h
  swap
  · next hM => cases h; exact congrArg _ (if_neg hM)
  next hM =>
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, message_eq, view_f6] at h
  obtain ⟨b, hb, ch, hch, h⟩ := h
  simp only [if_pos hM, fixed_bind, fixed_xof, fixed_hash, PMF.pure_bind, ← h7, ← inputVec_eq hs hb, ← challenge_eq hs hch]
  split at h
  · next hp =>
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [if_pos hp, fixed_map, fixed_out hs ho, PMF.pure_bind]; rfl
  · next hp => cases h; rw [if_neg hp]; rfl
end Vrf.Lattice.Exec
