import Vrf.Lattice.Proof.Streams.Fill
/-! # Planted vectors and matrices, and the secrets of a key -/
noncomputable section
namespace Vrf.Lattice.Streams
open Classical Common Vrf.Streams Finset Function
variable {L q r n n' : ℕ} [NeZero q]

/-- The coefficients of a vector modulo q, in the order of section 1. -/
def coefs : (Fin n → Digest.Poly 256 (ZMod q)) ≃ (Fin (256 * n) → Fin q) where
  toFun b j := ⟨(b ⟨j / 256, by omega⟩ ⟨j % 256, by omega⟩).val, ZMod.val_lt _⟩
  invFun v i := .of fun u => (v ⟨256 * i + u, by omega⟩).val
  left_inv b := funext fun i => Digest.Poly.ext fun u => by
    simp only [Digest.Poly.of_apply, ZMod.natCast_zmod_val]
    congr 2 <;> omega
  right_inv v := funext fun j => Fin.ext (by
    simp only [Digest.Poly.of_apply, ZMod.val_natCast, Nat.div_add_mod]; exact Nat.mod_eq_of_lt (v j).isLt)
def rows {α : Type} : (Fin r → Fin n → Fin n' → α) ≃ (Fin (r * n * n') → α) where
  toFun A j := A j.divNat.divNat j.divNat.modNat j.modNat
  invFun v a i l := v (finProdFinEquiv (finProdFinEquiv (a, i), l))
  left_inv A := by
    funext a i l
    have e := finProdFinEquiv.symm_apply_apply (finProdFinEquiv (a, i), l)
    have e' := finProdFinEquiv.symm_apply_apply (a, i)
    rw [finProdFinEquiv_symm_apply, Prod.ext_iff] at e e'
    dsimp only at e e' ⊢
    rw [e.1, e.2, e'.1, e'.2]
  right_inv v := funext fun j => congrArg v (by
    rw [← finProdFinEquiv_symm_apply, Equiv.apply_symm_apply, ← finProdFinEquiv_symm_apply, Equiv.apply_symm_apply])
theorem filled_equiv {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : A ≃ B) (f : Stream L → B → Stream L) :
    filled (fun s a => f s (e a)) = filled f :=
  congrArg (unif (Stream L)).bind (funext fun s => by rw [← unif_map_equiv e, PMF.map_comp]; rfl)
/-- What is read back from a planted stream, unless a rare event occurs, has the law of what was planted. -/
theorem near_of_filled {A α : Type} [Fintype A] [Nonempty A] {f : Stream L → A → Stream L} (hf : filled f = unif _)
    {read : Stream L → α} {lift : A → α} {bad : Stream L → Prop} (h : ∀ s a, ¬ bad s → read (f s a) = lift a) :
    statDist ((unif (Stream L)).map read) ((unif A).map lift) ≤ ((unif (Stream L)).toOuterMeasure {s | bad s}).toReal := by
  conv_lhs => rw [← hf, PMF.map_bind, ← PMF.bind_const (unif (Stream L)) ((unif A).map lift)]
  exact statDist_bind_of_bad _ _ fun s _ c => by rw [PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun a => h s a c)
theorem plantVec_unif : filled (fun s (b : Fin n → Digest.Poly 256 (ZMod q)) => plantVec (L := L) s b) = unif _ :=
  (filled_equiv coefs fun s v => fill s 0 v).trans (fillSwap L 0 q _).fill_unif
theorem uniform_plantVec {s : Stream L} (b : Fin n → Digest.Poly 256 (ZMod q)) (h : ¬ RunsOut s 0 q (256 * n)) (i : Fin n)
    (u : Fin 256) : uniform (plantVec s b) 0 q (256 * i + u) = (b i u).val := by
  rw [plantVec, uniform_fill _ h ⟨256 * i + u, by omega⟩]
  simp only
  congr 4 <;> omega
theorem plant : Plant := by
  intro L q r n n' _
  have v (s : Stream L) (b : Fin n → Digest.Poly 256 (ZMod q)) (h : ¬ RunsOut s 0 q (256 * n)) :
      Vec.of n (uniform (plantVec s b) 0 q) = liftVec b := funext fun i => Digest.Poly.ext fun u => by
    simp only [Vec.of, Digest.Poly.of_apply, Nat.zero_add]; exact uniform_plantVec b h i u
  have f : filled (fun s (A : Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q)) => plantMat (L := L) s A) = unif _ :=
    (filled_equiv rows fun s v => plantVec s v).trans plantVec_unif
  have m (s : Stream L) (A : Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q)) (h : ¬ RunsOut s 0 q (256 * n' * n * r)) :
      Mat.draw r n n' q (plantMat s A) = liftMat A := by
    funext a i l; ext u
    have := uniform_plantVec (s := s) (rows A) (by rwa [show 256 * (r * n * n') = 256 * n' * n * r by ring])
      (finProdFinEquiv (finProdFinEquiv (a, i), l)) u
    rw [show rows A (finProdFinEquiv (finProdFinEquiv (a, i), l)) = A a i l from congrFun₃ (rows.left_inv A) a i l] at this
    refine Eq.trans (congrArg (uniform (plantMat s A) 0 q) ?_) this
    simp only [finProdFinEquiv_apply_val]; ring
  exact ⟨⟨plantVec_unif, v, near_of_filled plantVec_unif v⟩, f, m, near_of_filled f m⟩

variable {p : PMF ℤ}
theorem reads_vec (n : ℕ) : Reads p (256 * n) (Vec.of n ·) (vecLaw p n) :=
  ((Reads.one.each 256).each n).congr (by ring) (fun _ => funext fun _ => funext fun _ => by simp [Vec.of]) rfl
theorem reads_blocks (r n : ℕ) : Reads p (256 * n * r) (Blocks.of r n ·) (blocksLaw p r n) :=
  ((reads_vec n).each r).congr rfl (fun _ => funext fun _ => funext fun _ => funext fun _ => by
    simp [Blocks.of, Vec.of, Nat.add_assoc]) rfl
variable (P : Params)
/-- The secrets from s_0 and the ternary draws. -/
def secrets (s0 : Vec P.n0) (f : ℕ → ℤ) : Secrets P :=
  let a := 256 * (P.n1 + 4 * P.n2 + P.n6); let b := a + 256 * (P.L1.ℓ * P.n1 + P.L2.ℓ * P.n2)
  { s0 := s0
    s1 := .of _ f, s2 := .of _ f (256 * P.n1), s3 := .of _ f (256 * (P.n1 + P.n2)), s4 := .of _ f (256 * (P.n1 + 2 * P.n2))
    s5 := .of _ f (256 * (P.n1 + 3 * P.n2)), k := .of _ f (256 * (P.n1 + 4 * P.n2))
    e1 := .of _ _ f a, e2 := .of _ _ f (a + 256 * P.L1.ℓ * P.n1), e3 := .of _ _ f b, e4 := .of _ _ f (b + 1024 * P.n2)
    e5 := .of _ _ f (b + 2048 * P.n2), e6 := .of _ _ f (b + 3072 * P.n2), e7 := .of _ _ f (b + 3072 * P.n2 + 256 * P.r6 * P.n6) }
/-- Ideal secrets with s_0 = 0. -/
def idealRest : PMF (Secrets P) := do
  let s1 ← vecLaw tern _; let s2 ← vecLaw tern _; let s3 ← vecLaw tern _; let s4 ← vecLaw tern _; let s5 ← vecLaw tern _
  let k ← vecLaw tern _
  let e1 ← blocksLaw tern _ _; let e2 ← blocksLaw tern _ _; let e3 ← blocksLaw tern _ _; let e4 ← blocksLaw tern _ _
  let e5 ← blocksLaw tern _ _; let e6 ← blocksLaw tern _ _; let e7 ← blocksLaw tern _ _
  pure ⟨0, s1, s2, s3, s4, s5, k, e1, e2, e3, e4, e5, e6, e7⟩
theorem idealSecrets_eq : idealSecrets P = (weighted (256 * P.n0) P.weight).bind fun s0 => (idealRest P).map fun S =>
    { S with s0 := .of _ fun i => if h : i < 256 * P.n0 then s0 ⟨i, h⟩ else 0 } :=
  ext_mean fun g => by simp only [idealSecrets, idealRest, bind, pure, mean_map, mean_bind, mean_pure]
theorem vec_shift (n : ℕ) (f : ℕ → ℤ) (a k : ℕ) : Vec.of n (fun i => f (a + i)) k = Vec.of n f (a + k) :=
  funext fun _ => funext fun _ => by simp [Vec.of, Nat.add_assoc]
theorem blocks_shift (r n : ℕ) (f : ℕ → ℤ) (a k : ℕ) : Blocks.of r n (fun i => f (a + i)) k = Blocks.of r n f (a + k) :=
  funext fun _ => by simp [Blocks.of, vec_shift, Nat.add_assoc]
theorem reads_secrets : Reads tern (ternaries P) (secrets P 0) (idealRest P) := by
  refine ((reads_vec _).bind fun s1 => (reads_vec _).bind fun s2 => (reads_vec _).bind fun s3 => (reads_vec _).bind fun s4 =>
    (reads_vec _).bind fun s5 => (reads_vec _).bind fun k => (reads_blocks _ _).bind fun e1 => (reads_blocks _ _).bind fun e2 =>
    (reads_blocks _ _).bind fun e3 => (reads_blocks _ _).bind fun e4 => (reads_blocks _ _).bind fun e5 =>
    (reads_blocks _ _).bind fun e6 => (reads_blocks _ _).bind fun e7 =>
      Reads.pure (⟨0, s1, s2, s3, s4, s5, k, e1, e2, e3, e4, e5, e6, e7⟩ : Secrets P)).congr
    (by unfold ternaries; ring) (fun f => ?_) rfl
  simp only [secrets, ← Nat.add_assoc, vec_shift, blocks_shift]
  congr 2 <;> ring
theorem fixedWeight_congr {s s' : Stream L} {b : ℕ} (h : ∀ k : Fin L, k.val < b → s k = s' k) :
    ∀ n c start, start + 24 * n ≤ b → fixedWeight s n c start = fixedWeight s' n c start
  | 0, _, _, _ => rfl
  | n + 1, c, start, l => by
    simp only [fixedWeight, word_congr (start := start) (size := 24) fun k _ _ => h k (by omega),
      fixedWeight_congr h n _ (start + 24) (by omega)]
theorem repeats_blank {start M : ℕ} (s : Stream L) :
    repeats (blank (fun k => 0 ≤ k ∧ k < 0 + start) s) start M = repeats s start M := by
  simp only [repeats, tries]
  exact congrArg _ (List.map_congr_left fun j _ => congrArg (· % _) (word_congr fun k l _ => if_neg (by omega)))
/-- Two parts of a stream, each close to its law and independent of the pattern, are jointly so. -/
theorem near_join {α β γ δ : Type} {r : Stream L → α} {w : Stream L → β} {φ : Stream L → γ} {ψ : Stream L → Stream L}
    {p : PMF α} {p' : PMF β} {ε ε' : ℝ} (a : Near r (fun s => (w s, φ s)) p ε) (b : Near w ψ p' ε') (h : ∀ s, φ (ψ s) = φ s)
    (j : α → β → δ) : Near (fun s => j (r s) (w s)) φ (p'.bind fun y => p.map (j · y)) (ε' + ε) := by
  have b' := (statDist_map _ _ fun x : β × Stream L => (id x.1, φ x.2)).trans b
  rw [both_map, PMF.map_id, PMF.map_comp, PMF.map_comp] at b'
  simp only [comp_def, h, id] at b'
  have c := (statDist_map _ _ fun x : α × β × γ => (j x.1 x.2.1, x.2.2)).trans ((statDist_triangle ..).trans
    (add_le_add a ((statDist_both _ _ _ _).trans (add_le_add (statDist_self _).le b'))))
  rw [PMF.map_comp, zero_add, add_comm] at c
  refine (le_of_eq (congrArg₂ statDist rfl (ext_mean fun g => ?_))).trans c
  simp only [both, mean_map, mean_bind]
  exact mean_comm ..
theorem toReal_le_pow {x : ENNReal} {t : ℕ} (h : x ≤ 2⁻¹ ^ t) : x.toReal ≤ 2⁻¹ ^ t := by
  simpa using ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) h
theorem key_of (hW : Weight) (hS : Sets) : Key := by
  intro P hP
  have W := hW P.stream _ P.weight 0 hP.2.2.1
  have c := near_join (φ := Secrets.repeats P) (near_ternary (start := P.afterWeight) (reads_secrets P) _ fun s v =>
      Prod.ext (funext fun i => by rw [fixedWeight_congr (fill_before (start := P.afterWeight) v) _ _ 0 (Nat.zero_add _).le])
        (repeats_fill v))
    (W.2 ((Nat.zero_add _).le.trans hP.2.1)) repeats_blank
    fun S s0 => { S with s0 := .of _ fun i => if h : i < 256 * P.n0 then s0 ⟨i, h⟩ else 0 }
  have r := toReal_le_pow (hS.2 P hP (P.afterWeight, 255, ternaries P) (by simp [uses]))
  rw [← idealSecrets_eq, Nat.cast_mul, Nat.cast_ofNat] at c
  have e (s : P.Stream) : (fun i => (fixedWeight s (256 * P.n0) P.weight 0).getD i 0) =
      fun i => if h : i < 256 * P.n0 then (fixedWeight s (256 * P.n0) P.weight 0).getD i 0 else 0 := funext fun i => by
    split_ifs with h
    · rfl
    · exact List.getD_eq_default _ _ (by rw [(W.1 s).1]; omega)
  have e' : Secrets.draw P = fun s => { secrets P 0 (ternary s P.afterWeight) with
      s0 := .of _ fun i => if h : i < 256 * P.n0 then (fixedWeight s (256 * P.n0) P.weight 0).getD i 0 else 0 } := funext fun s => by
    rw [← e s]; simp only [Secrets.draw, secrets]
  dsimp only at c r
  rw [e']
  unfold Near at c ⊢
  exact le_trans c (add_le_add le_rfl r)
end Vrf.Lattice.Streams
