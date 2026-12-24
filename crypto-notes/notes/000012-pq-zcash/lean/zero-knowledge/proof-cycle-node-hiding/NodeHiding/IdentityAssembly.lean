import NodeHiding.IdentityLinearSteps
/-! The identity. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F

theorem sum_pad (f : Pad → F) : ∑ k, f k = ∑ i, f (n1 i) + ∑ e, (f (n2 e false) + f (n2 e true))
    + (f (n3 false) + f (n3 true)) + ∑ l, (f (n4 l false) + f (n4 l true))
    + ∑ e, (f (l1 e false) + f (l1 e true)) + f l2 + ∑ e, (f (l4 e false) + f (l4 e true)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, sum_add_distrib]
  ring

theorem nat_sum (n : ℕ) (y : ℕ → F) (g g' : Fin n → F) :
    ∑ i ∈ range n, (nat g i + (y i + y i ^ 2) * nat g' i) * ∏ i' ∈ Ico (i + 1) n, y i'
      = ∑ e : Fin n, (g e + (y e + y e ^ 2) * g' e) * ∏ i' ∈ Ico (e + 1 : ℕ) n, y i' := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => (nat g i + (y i + y i ^ 2) * nat g' i) * ∏ i' ∈ Ico (i + 1) n, y i') n]
  exact sum_congr rfl fun e _ => by simp only [nat, e.2, dif_pos, Fin.eta]

variable [CharP F 2]
theorem run_fin (n k : ℕ) (A B : ℕ → ℕ → F) (y : ℕ → F) (m m' g g' : Fin n → F)
    (hm : ∀ e, m e = (hS n k A B y e).coeff 0 + 1 * g e) (hm' : ∀ e, m' e = (hS n k A B y e).coeff 2 + 1 * g' e)
    (c0 : F) : sumRun y (nat m) (nat m') c0 n = St n k A B y n + (c0 - St n k A B y 0) * ∏ i ∈ range n, y i
      + ∑ e : Fin n, (g e + (y e + y e ^ 2) * g' e) * ∏ i' ∈ Ico (e + 1 : ℕ) n, y i' := by
  rw [← nat_sum, ← sumRun_eq n k A B y (nat m) (nat m') (nat g) (nat g') _
    (fun e he => by simp only [nat, dif_pos he, hm, one_mul])
    (fun e he => by simp only [nat, dif_pos he, hm', one_mul]) n le_rfl, add_sub_cancel]

omit [CharP F 2] in
theorem pads (c : ℕ → Coin F) (g : Pad → F) : ∑ k, cf S c k * g k =
    (((σ6 S).eval (z c) * ∑ i : Fin 63, g (n1 i) * z c ^ (i : ℕ)
      + ∑ e : Fin 20, ((rr S c e + y c e) * g (n2 e false) + (rr S c e + y c e ^ 2) * g (n2 e true))
      + lam1 c * g (n3 false) + lam1 c ^ 2 * g (n3 true)
      + ∑ l : Fin 3, lam1 c * (αl c l * g (n4 l false) + α c * αl c l * g (n4 l true))) * ∏ e ∈ range 8, ℓ c e
    + ∑ e : Fin 8, (g (l1 e false) + (ℓ c e + ℓ c e ^ 2) * g (l1 e true)) * ∏ i' ∈ Ico (e + 1 : ℕ) 8, ℓ c i'
    + lam2 c * g l2) * ∏ e ∈ range 6, ϑ c e
    + ∑ e : Fin 6, (g (l4 e false) + (ϑ c e + ϑ c e ^ 2) * g (l4 e true)) * ∏ i' ∈ Ico (e + 1 : ℕ) 6, ϑ c i' := by
  rw [sum_pad]
  simp only [cf, Bool.toNat_false, Bool.toNat_true]
  generalize (∏ e ∈ range 8, ℓ c e) = a
  generalize (∏ e ∈ range 6, ϑ c e) = b
  generalize (σ6 S).eval (z c) = s
  rw [add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, mul_sum,
    add_assoc _ (lam1 c * _ * _ * _)]
  simp only [sum_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals first | exact sum_congr rfl fun _ _ => by ring | ring

variable {S P} {x : Fin 8 → K} {W : ℕ → ℕ → K}
theorem front (h : Sat S P x W) (G : ℕ → F) (c : ℕ → Coin F) (m g : Pad → F) (hm : m = sent S P W G c)
    (hg : g = fun k => G (pos k)) :
    (σ6 S).eval (z c) * ∑ i : Fin 63, m (n1 i) * z c ^ (i : ℕ)
      + ∑ e : Fin 20, ((rr S c e + y c e) * m (n2 e false) + (rr S c e + y c e ^ 2) * m (n2 e true))
      + lam1 c * m (n3 false) + lam1 c ^ 2 * m (n3 true)
      + ∑ l : Fin 3, (η c ^ (l : ℕ) * m (n4 l false) * m (n4 l true) + αl c l * m (n4 l false)
        + α c * αl c l * m (n4 l true)) + α c ^ 8 * ext 3 (y c) (fun i => ι (nat x i)) 0
    = St 8 64 (NN S P c) (Zb S W c) (ℓ c) 0 + ip (Γ S P c) W
      + ((σ6 S).eval (z c) * ∑ i : Fin 63, g (n1 i) * z c ^ (i : ℕ)
      + ∑ e : Fin 20, ((rr S c e + y c e) * g (n2 e false) + (rr S c e + y c e ^ 2) * g (n2 e true))
      + lam1 c * g (n3 false) + lam1 c ^ 2 * g (n3 true)
      + ∑ l : Fin 3, lam1 c * (αl c l * g (n4 l false) + α c * αl c l * g (n4 l true))) := by
  have m1 : ∀ i, m (n1 i) = (h1 S P W c /ₘ σ6 S).coeff i + 1 * g (n1 i) := fun i => by rw [hm, hg]; rfl
  have m2 : ∀ e, m (n2 e false) = (h2 S P W c e).coeff 1 + 1 * g (n2 e false) := fun i => by rw [hm, hg]; rfl
  have m2' : ∀ e, m (n2 e true) = (h2 S P W c e).coeff 2 + 1 * g (n2 e true) := fun i => by rw [hm, hg]; rfl
  have m3 : m (n3 false) = ∑ l : Fin 3, η c ^ (l : ℕ) *
      (va S P W c 0 l * g (n4 l true) + va S P W c 1 l * g (n4 l false)) + 1 * g (n3 false) := by rw [hm, hg]; rfl
  have m3' : m (n3 true) = ∑ l : Fin 3, η c ^ (l : ℕ) * (g (n4 l false) * g (n4 l true)) + 1 * g (n3 true) := by
    rw [hm, hg]; rfl
  have m4 : ∀ l, m (n4 l false) = va S P W c 0 l + lam1 c * g (n4 l false) := fun i => by rw [hm, hg]; rfl
  have m4' : ∀ l, m (n4 l true) = va S P W c 1 l + lam1 c * g (n4 l true) := fun i => by rw [hm, hg]; rfl
  clear hm hg
  have a1 : ∑ i : Fin 63, m (n1 i) * z c ^ (i : ℕ) = ∑ i : Fin 63, (h1 S P W c /ₘ σ6 S).coeff i * z c ^ (i : ℕ)
      + ∑ i : Fin 63, g (n1 i) * z c ^ (i : ℕ) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [m1]; ring
  have a2 : ∑ e : Fin 20, ((rr S c e + y c e) * m (n2 e false) + (rr S c e + y c e ^ 2) * m (n2 e true))
      = ∑ e : Fin 20, ((rr S c e + y c e) * (h2 S P W c e).coeff 1 + (rr S c e + y c e ^ 2) * (h2 S P W c e).coeff 2)
      + ∑ e : Fin 20, ((rr S c e + y c e) * g (n2 e false) + (rr S c e + y c e ^ 2) * g (n2 e true)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [m2, m2']; ring
  have b1 := node_quotient_eval h c (z c)
  have b2 := node_sum_identity S P W c
  have b3 := lane0_claim S P W c
  have b4 := ip_Γ S P W c
  have v : ∀ κ l, ext 20 (y c) (lw S (ww P W) κ (l + 1)) 0 = va S P W c κ (l + 1) := fun κ l =>
    congrArg (fun A => ext 20 (y c) A 0) (funext fun v => (lane_eval S P W κ l v _).symm)
  have w3 : ext 14 (sh 6 (y c)) (ww P W 3) 0 = 0 := by
    rw [ext_top]; exact sum_eq_zero fun r hr => by rw [h.lin r (by simpa using hr), mul_zero]
  have px : ext 3 (y c) (fun i => ι (nat x i)) 0 = ∑ i ∈ range 8, eqn 3 (y c) i * ι (W 64 (168 + i)) := by
    rw [ext_top]
    exact sum_congr rfl fun i hi => by rw [h.pub ⟨i, mem_range.mp hi⟩, nat, dif_pos (mem_range.mp hi)]
  rw [gam, w3, sum_range_succ, sum_range_one, v, v, v, v, v, v] at b4
  have α0 : αl c 0 = α c := rfl
  rw [a1, a2, px, m3, m3', b4, ← b3, mul_add, b1]
  simp only [Fin.sum_univ_three, m4, m4', Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.reduceAdd, α0] at b2 ⊢
  linear_combination b2 + (η c ^ 0 * (va S P W c 0 0 + lam1 c * g (n4 0 false)) * (va S P W c 1 0 + lam1 c * g (n4 0 true))
    + η c ^ 1 * (va S P W c 0 1 + lam1 c * g (n4 1 false)) * (va S P W c 1 1 + lam1 c * g (n4 1 true))
    + η c ^ 2 * (va S P W c 0 2 + lam1 c * g (n4 2 false)) * (va S P W c 1 2 + lam1 c * g (n4 2 true))) * two0 (F := F)

theorem ident' (h : Sat S P x W) (G : ℕ → F) (c : ℕ → Coin F) :
    runc S P x c (sent S P W G c) (ss S W c) = dot (W' S P c) (ff W c) + dot (GG S c) G := by
  have L1 := run_fin 8 64 (NN S P c) (Zb S W c) (ℓ c) (fun e => sent S P W G c (l1 e false))
    (fun e => sent S P W G c (l1 e true)) (fun e => G (pos (l1 e false))) (fun e => G (pos (l1 e true)))
    (fun e => rfl) (fun e => rfl)
  have L4 := run_fin 6 16384 (fun p ν => row (WW S P c) ν p) (fun p ν => ι (row W ν p)) (ϑ c)
    (fun e => sent S P W G c (l4 e false)) (fun e => sent S P W G c (l4 e true))
    (fun e => G (pos (l4 e false))) (fun e => G (pos (l4 e true))) (fun e => rfl) (fun e => rfl)
  have A : St 6 16384 (fun p ν => row (WW S P c) ν p) (fun p ν => ι (row W ν p)) (ϑ c) 6
      = dot (W' S P c) (ff W c) := St_end ..
  have C : ∑ i ∈ range 64, nn S P c i * ss S W c i = St 8 64 (NN S P c) (Zb S W c) (ℓ c) 8
      + lam2 c * ∑ i ∈ range 64, nn S P c i * oo S W c i := by
    rw [St_end, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [ss_eq, nn]; ring
  have D : sent S P W G c l2 = ∑ i ∈ range 64, nn S P c i * oo S W c i + ι (row W 42 96) + 1 * G (pos l2) := rfl
  simp only [runc]
  rw [L4, L1, A, rows_ip, ip_WW, C, D, front h G c _ _ rfl rfl, dot_GG, pads]
  linear_combination ((St 8 64 (NN S P c) (Zb S W c) (ℓ c) 8
    + lam2 c * ∑ i ∈ range 64, nn S P c i * oo S W c i) * ∏ e ∈ range 6, ϑ c e) * two0 (F := F)
end NodeHiding
