import SpendBinding
open Finset QueryDatabase FeedForward
namespace GrayBox

/-- An event of density below 1 fails somewhere. -/
theorem exists_not {X : Type*} [Fintype X] [Nonempty X] {P : X → Prop} {e : ℝ} (h : Dens P e) (he : e < 1) :
    ∃ x, ¬ P x := by
  classical
  by_contra n
  simp only [not_exists, not_not] at n
  unfold Dens at h
  rw [filter_true_of_mem fun x _ => n x, card_univ] at h
  have : (0 : ℝ) < Fintype.card X := by simp [Fintype.card_pos]
  nlinarith

/-! ## The sizes of profile P1 -/
namespace P1
set_option exponentiation.threshold 2000
abbrev B := GaloisField 2 8
abbrev K := GaloisField 2 64
abbrev E := GaloisField 2 896
abbrev Key := Fin 32 → B
abbrev V := Fin 16 → K
abbrev N := Fin 4 → K
abbrev Program := Prog Key (Key × Key × Key) (Fin 32 → K) K V E N
abbrev Columns := Fin 32 ⊕ Fin 32 → V
noncomputable instance : Fintype B := Fintype.ofFinite _
noncomputable instance : Fintype K := Fintype.ofFinite _
noncomputable instance : Fintype E := Fintype.ofFinite _

theorem card_B : Fintype.card B = 2 ^ 8 := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by norm_num)]
theorem card_K : Fintype.card K = 2 ^ 64 := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 64 (by norm_num)]
theorem card_E : Fintype.card E = 2 ^ 896 := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 896 (by norm_num)]
theorem card_Key : Fintype.card Key = 2 ^ 256 := by rw [Fintype.card_fun, card_B, ← pow_mul]; rfl
theorem card_V : Fintype.card V = 2 ^ 1024 := by rw [Fintype.card_fun, card_K, ← pow_mul]; rfl
theorem card_N : Fintype.card N = 2 ^ 256 := by rw [Fintype.card_fun, card_K, ← pow_mul]; rfl

/-- The allowed sets: batches of 2^k slots for k from 0 to 10, with k + 16 grinding bits. -/
abbrev Par := Fin 11
noncomputable def dens (k : Par) : ℝ := 1 / 2 ^ (k.val + 16)
/-- Every allowed set has the same product of density and outputs. -/
theorem dens_mul (k : Par) : dens k * (2 * 2 ^ k.val : ℕ) = 1 / 2 ^ 15 := by
  unfold dens; push_cast; rw [pow_add]; field_simp

/-- The terms of `supply_rom` and `no_burn_rom` at P1, for all the allowed sets together and a window of 2^20 records:
just above 2^-257 for addresses, 2^-142 for records, and just above Q² 2^-247 + Q 2^-221 for event 7. -/
theorem terms :
    (Fintype.card Key * (Fintype.card Key + 1) / 2 * Fintype.card Key / Fintype.card V : ℝ) = (1 + 1 / 2 ^ 256) / 2 ^ 257 ∧
    (1 / 2 ^ 15 * (2 * Fintype.card (Key × Key × Key) / Fintype.card E) : ℝ) = 1 / 2 ^ 142 ∧
    ∀ Q : ℝ, (Q ^ 2 * (1 / 2 ^ 15 * ((2 ^ 20 : ℕ) + 1)) ^ 2
      + Q * (2 * 2 ^ 10 * (2 ^ 20 + 1) : ℕ) * (1 / 2 ^ 15 * ((2 ^ 20 : ℕ) + 1))) / (2 * Fintype.card N)
      = (1 + 1 / 2 ^ 20) ^ 2 * (Q ^ 2 / 2 ^ 247 + Q / 2 ^ 221) := by
  simp only [Fintype.card_prod, card_Key, card_V, card_E, card_N]
  exact ⟨by norm_num, by norm_num, fun Q => by push_cast; ring⟩

/-- The fixed code of the page exists at these sizes. E is an extension of K with coordinates c, eta(chi) is the first
four words of chi, and (V, a) is packed into m₁ = (V, a₁, …, a₁₃) and m₂ = (a₁₄, a₁₅, a₁₆, 0, …). The last part is
the form in which the next two theorems use eta. -/
theorem fixed_code : ∃ (_ : Algebra K E) (c : E ≃ₗ[K] (Fin 14 → K)) (f : FixedCode Key (Fin 32) K V E N),
    (∀ x j, f.eta x j = c x (Fin.castAdd 10 j)) ∧
    (∀ v a, c (f.pack (v, a)).1 = Matrix.vecCons v (fun j : Fin 13 => a (Fin.castAdd 3 j)) ∧
      c (f.pack (v, a)).2 = Fin.append (fun j : Fin 3 => a (Fin.natAdd 13 j)) (0 : Fin 11 → K)) ∧
    ∃ e : E ≃ N × (Fin 10 → K), ∀ x, f.eta x = (e x).1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  obtain ⟨φ⟩ : Nonempty (B →ₐ[ZMod 2] K) := FiniteField.nonempty_algHom_iff_finrank_dvd.mpr (by
    rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by norm_num)]; norm_num)
  obtain ⟨ψ⟩ : Nonempty (K →ₐ[ZMod 2] E) := FiniteField.nonempty_algHom_iff_finrank_dvd.mpr (by
    rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by norm_num)]; norm_num)
  letI : Algebra K E := ψ.toRingHom.toAlgebra
  have r : Module.finrank K E = 14 := by
    have := Module.card_eq_pow_finrank (K := K) (V := E)
    rw [card_E, card_K, ← pow_mul] at this
    have := Nat.pow_right_injective (le_refl 2) this
    omega
  let c := (Module.finBasisOfFinrankEq K E r).equivFun
  let pack : K × V → E × E := fun p => (c.symm (Matrix.vecCons p.1 fun j : Fin 13 => p.2 (Fin.castAdd 3 j)),
    c.symm (Fin.append (fun j : Fin 3 => p.2 (Fin.natAdd 13 j)) (0 : Fin 11 → K)))
  have inj : pack.Injective := by
    rintro ⟨v, a⟩ ⟨v', a'⟩ h
    have h1 := c.symm.injective (congrArg Prod.fst h)
    have h2 := c.symm.injective (congrArg Prod.snd h)
    refine Prod.ext (congrFun h1 0) (funext fun j => ?_)
    refine Fin.addCases (m := 13) (n := 3) (fun i => ?_) (fun i => ?_) j
    · exact congrFun h1 i.succ
    · simpa only [Fin.append_left] using congrFun h2 (Fin.castAdd 11 i)
  refine ⟨inferInstance, c, ⟨⟨⟨fun a j => φ (a j), by ext; simp⟩, by intros; ext; simp⟩, pack, g,
    fun x j => c x (Fin.castAdd 10 j), fun a b h => funext fun j => φ.injective (congrFun h j), inj, ?_⟩,
    fun _ _ => rfl, fun v a => ⟨c.apply_symm_apply _, c.apply_symm_apply _⟩,
    c.toEquiv.trans (Fin.appendEquiv 4 10).symm, fun _ => rfl⟩
  rw [orderOf_units, hg, Nat.card_units, GaloisField.card 2 64 (by norm_num)]

/-- An oracle answer: the matrix, the record challenge (chi, eta') and 26 grinding bits, read as a number. -/
abbrev Answer := Columns × E × N × Fin (2 ^ 26)
/-- The set k asks that the top k + 16 of the 26 bits be zero. -/
def valid (k : Par) (x : Answer) : Prop := x.2.2.2.val < 2 ^ (10 - k.val)

/-- The answers have the distributions that `supply_rom` and `no_burn_rom` ask for, under every allowed set. -/
theorem answers (f : FixedCode Key (Fin 32) K V E N) (e : E ≃ N × (Fin 10 → K)) (he : ∀ x, f.eta x = (e x).1) :
    Reg (fun _ : Answer => True) (fun x => x.1) 1 ∧ ∀ k, Reg (valid k) (fun x => x.2.1) (dens k) ∧
      Reg (valid k) (fun x => (f.eta x.2.1, x.2.2.1)) (dens k) := by
  have c : ∀ k : Par, Dens (fun w : Fin (2 ^ 26) => w.val < 2 ^ (10 - k.val)) (dens k) := fun k => by
    have a : (univ.filter fun w : Fin (2 ^ 26) => w.val < 2 ^ (10 - k.val)).card ≤ 2 ^ (10 - k.val) := by
      rw [Fin.card_filter_val_lt]; exact min_le_right _ _
    have b : dens k * Fintype.card (Fin (2 ^ 26)) = (2 ^ (10 - k.val) : ℕ) := by
      have : 26 = 10 - k.val + (k.val + 16) := by omega
      rw [Fintype.card_fin, dens]; push_cast
      rw [show (67108864 : ℝ) = 2 ^ (10 - k.val + (k.val + 16)) by rw [← this]; norm_num, pow_add _ (10 - k.val)]
      field_simp
    unfold Dens
    rw [b, Nat.cast_le]
    convert a
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · have := reg_equiv (X := Answer) (Ω := Columns) (Wb := Unit) (T := E × N × Fin (2 ^ 26))
      ⟨fun x => (x.1, (), x.2), fun y => (y.1, y.2.2), fun _ => rfl, fun _ => rfl⟩ ()
    simpa using this
  · exact reg_set (X := Answer) (T := Columns × N)
      ⟨fun x => (x.2.1, x.2.2.2, x.1, x.2.2.1), fun y => (y.2.2.1, y.1, y.2.2.2, y.2.1), fun _ => rfl, fun _ => rfl⟩
      _ _ (c k)
  · simp only [he]
    exact reg_set (X := Answer) (T := Columns × (Fin 10 → K))
      ⟨fun x => (((e x.2.1).1, x.2.2.1), x.2.2.2, x.1, (e x.2.1).2),
        fun y => (y.2.2.1, e.symm (y.1.1, y.2.2.2), y.1.2, y.2.1), fun _ => by simp, fun _ => by simp⟩ _ _ (c k)

/-- **Theorem 3 at P1**, for a ledger that mixes all the allowed sets, lone postings among them. -/
theorem no_burn_bound {Y Cr D : Type*} [DecidableEq Y] [Fintype Y] (f : FixedCode Key (Fin 32) K V E N)
    (e : E ≃ N × (Fin 10 → K)) (he : ∀ x, f.eta x = (e x).1) (qc : Cr → Y) (hc : qc.Injective) (q3 : D → Y)
    (h3 : q3.Injective) (Gc : Cr → Program)
    (C : List (Y × Answer) → D → Before Par Key Key Key (Fin 32) (Fin 32) K V E N) (hC : Stable q3 C)
    (c1 : ∀ l d, (C l d).outs.card ≤ 2 * 2 ^ (C l d).par.val ∧ (C l d).window.card ≤ 2 ^ 20 ∧
      (C l d).bases.card ≤ 2 * 2 ^ (C l d).par.val)
    (Q : ℕ) (t : DT Y Answer) (hQ : t.depthLE Q) (Win Fail : List (Y × Answer) → Prop) (ep : ℝ) (hF : PrLe t Fail ep)
    (hW : ∀ l, Win l → ¬ Fail l → ∃ c x nT, lg l (qc c) = some x ∧ ∃ w : Ledger f (Gc c) x.1 nT, w.Harmed ∧
      ∀ j, ∃ d u, w.Asked q3 valid (·.2.1) C l j d u ∧ w.Listed (·.2.2.1) (C l d) j u) :
    PrLe t Win (ep + (Q * ((1 + 1 / 2 ^ 256) / 2 ^ 257) + Q * (1 / 2 ^ 142))
      + (1 + 1 / 2 ^ 20) ^ 2 * (Q ^ 2 / 2 ^ 247 + Q / 2 ^ 221)) := by
  have a := answers f e he
  have := no_burn_rom f qc hc q3 h3 Gc (·.1) a.1 valid (·.2.1) (·.2.2.1) dens (fun k => by unfold dens; positivity)
    (fun k => (a.2 k).1) (fun k => (a.2 k).2) C hC (fun k => 2 ^ k.val) (2 ^ 10) (2 ^ 20) (1 / 2 ^ 15) (by positivity)
    (fun k => Nat.pow_le_pow_right (by norm_num) (by omega)) (fun k => (dens_mul k).le) c1 Q t hQ Win Fail ep hF hW
  rwa [terms.1, terms.2.1, terms.2.2] at this

open Classical in
/-- For every program there is a good ledger in which money moves. Slot 0 deposits v₁ + v₂ into notes of v₁ and v₂ for
one address, for any amounts in range. Slot 1 is an exit that spends the first note. The second is claimed, and the
pool holds v₂.
The last part gives the hypotheses of `no_burn`: both slots answer one record challenge, and event 7 is false. -/
theorem ledger (f : FixedCode Key (Fin 32) K V E N) (e : E ≃ N × (Fin 10 → K)) (he : ∀ x, f.eta x = (e x).1)
    (G : Program) (v₁ v₂ : ℕ) (l₁ : v₁ < 2 ^ 52) (l₂ : v₂ < 2 ^ 52) :
    ∃ (R : Columns) (w : Ledger f G R 2) (c : Claims w Unit), w.Good ∧ w.net 0 = -(v₁ + v₂) ∧ w.net 1 = v₁ ∧
      w.dummy (1, 0) = false ∧ c.v () = v₂ ∧ w.pool = v₂ ∧
      ∃ window : Finset Kˣ, window.card ≤ 2 ∧ (∀ o p, w.pos o = some p → p ∈ window) ∧ (∀ j, w.chi j = w.chi 0 ∧ w.eta' j = w.eta' 0) ∧
        ¬ Event7 (id : Unit → Unit) (fun _ _ => items f G R (univ.image w.out) window (univ.image w.base))
          (fun _ _ _ => True) id [((), (f.eta (w.chi 0), w.eta' 0))] := by
  classical
  have g0 : f.g ≠ 0 := fun z => by have := f.order; simp [z] at this
  obtain ⟨R, hR⟩ := exists_not (bad_a_density f.em G) (by rw [terms.1]; norm_num)
  let z : Key × Key × Key := 0
  let out : ℕ → Out K V E := fun v => ⟨G.M0 z, G.Mp z, f.g ^ v, G.addr f.em R z⟩
  let p : Kˣ := Units.mk0 f.g g0
  have p1 : (p : K) - 1 ≠ 0 := sub_ne_zero.mpr fun z => by
    have := f.order
    rw [show f.g = 1 from z, orderOf_one] at this
    norm_num at this
  have hη : ∀ c, Dens (fun x => f.eta x = c) (1 / Fintype.card N) := fun c => by
    have := reg_equiv (X := E) (Ω := N) (Wb := Unit) (T := Fin 10 → K)
      ⟨fun x => ((e x).1, (), (e x).2), fun y => e.symm (y.1, y.2.2), fun _ => by simp, fun _ => by simp⟩ () c
    simpa [he] using this
  have d := fun v => bad_r_density f.em G f.pack f.pack_inj R (out v)
  obtain ⟨chi, hchi⟩ := exists_not ((((d v₁).or (d v₂)).or (d 0)).or
    (hη (((p : K) - 1)⁻¹ • (G.Nf (G.nk z.1) 1 - G.Nf (G.nk z.1) p)))) (by
      rw [Fintype.card_prod, Fintype.card_prod, card_Key, card_E, card_N]; norm_num)
  simp only [not_or] at hchi
  obtain ⟨⟨⟨h5, h3⟩, h0⟩, hn⟩ := hchi
  let n5 := nullifier f G z 1 chi
  let n3 := nullifier f G z p chi
  have n53 : n5 ≠ n3 := fun t => hn (by
    rw [eq_inv_smul_iff₀ p1, sub_smul, one_smul, sub_eq_sub_iff_add_eq_add, add_comm]
    simpa [n5, n3, nullifier] using t.symm)
  -- three more values for the dummies
  obtain ⟨T, hT, cT⟩ := exists_subset_card_eq (s := (univ : Finset N) \ {n5, n3}) (n := 3) (by
    have := card_le_two (a := n5) (b := n3)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_N]
    have : 5 ≤ 2 ^ 256 := by norm_num
    omega)
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.mp cT
  have m : ∀ x ∈ ({a, b, c} : Finset N), x ≠ n5 ∧ x ≠ n3 := fun x hx => by simpa using hT hx
  have ma := m a (by simp); have mb := m b (by simp); have mc := m c (by simp)
  let val : Fin 2 × Fin 2 → ℕ := fun o => ![![v₁, v₂], ![0, 0]] o.1 o.2
  let nf : Fin 2 × Fin 2 → N := fun o => ![![a, b], ![n5, c]] o.1 o.2
  let w : Ledger f G R 2 :=
    { chi := fun _ => chi, eta' := fun _ => 0, net := ![-(v₁ + v₂), v₁]
      net_lt := by intro j; fin_cases j <;> simp [abs_lt] <;> omega
      out := fun o => out (val o), val := val
      pos := fun o => ![![some 1, some p], ![none, none]] o.1 o.2
      val_lt := by rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [val] <;> omega
      out_V := fun _ => rfl
      pos_inj := by
        have : p ≠ 1 := fun t => p1 (by simp [t])
        rintro ⟨i, j⟩ ⟨i', j'⟩ q
        fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp <;> grind
      z := fun _ => z, Vv := fun o => ![![1, 1], ![f.g ^ v₁, 1]] o.1 o.2
      dummy := fun o => ![![true, true], ![false, true]] o.1 o.2, nf := nf
      dummy_V := by rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
      base := fun o => ![![a, b], ![a, c]] o.1 o.2
      dummy_nf := by rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [nf]
      real := by
        rintro ⟨i, j⟩ h
        fin_cases i <;> fin_cases j <;> simp at h
        exact ⟨(0, 0), 1, rfl, rfl, rfl⟩
      nf_inj := by
        rintro ⟨i, j⟩ ⟨i', j'⟩
        fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp [nf] <;> grind
      bal := by
        intro j
        fin_cases j <;> simp [out, val, zpow_add₀ g0]
        field_simp }
  refine ⟨R, w, ⟨fun _ => (0, 1), fun _ => p, fun _ => z, fun _ => v₂, fun _ => rfl, fun _ => by omega, fun _ => rfl,
    fun _ _ _ => rfl, ?_⟩, ⟨hR, ?_⟩, rfl, rfl, rfl, rfl, by simp [Ledger.pool, w], {1, p}, card_le_two, ?_,
    fun _ => ⟨rfl, rfl⟩, ?_⟩
  · rintro _ ⟨i, j⟩
    fin_cases i <;> fin_cases j
    exacts [ma.2, mb.2, n53, mc.2]
  · rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    exacts [h5, h3, h0, h0]
  · rintro ⟨i, j⟩ q
    fin_cases i <;> fin_cases j <;> simp [w] <;> grind
  · have k : nkOf f G R (G.addr f.em R z) = G.nk z.1 := by
      have e : ∃ z', G.addr f.em R z' = G.addr f.em R z := ⟨z, rfl⟩
      rw [nkOf, dif_pos e]; exact (keys_eq f.em G hR e.choose_spec).1
    -- the kind and the value of each item
    have val : ∀ t ∈ items f G R (univ.image w.out) {1, p} (univ.image w.base),
        t.2 = some 1 ∧ nfp t (f.eta chi, 0) = n5 ∨ t.2 = some p ∧ nfp t (f.eta chi, 0) = n3 ∨
          t.2 = none ∧ nfp t (f.eta chi, 0) ≠ n5 ∧ nfp t (f.eta chi, 0) ≠ n3 := by
      intro t ht
      rcases (mem_items f G R).mp ht with ⟨o, ho, q, hq, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨i, -, rfl⟩ := mem_image.mp ho
        have ha : (w.out i).a = G.addr f.em R z := rfl
        rcases mem_insert.mp hq with rfl | hq
        · exact .inl ⟨rfl, by simp only [ha, k]; rfl⟩
        · obtain rfl := mem_singleton.mp hq
          exact .inr (.inl ⟨rfl, by simp only [ha, k]; rfl⟩)
      · obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_image.mp hx
        refine .inr (.inr ⟨rfl, ?_⟩)
        simp only [nfp, add_zero]
        fin_cases i <;> fin_cases j
        exacts [ma, mb, ma, mc]
    rintro ⟨_, _, x, x', t, t', r, r', -, -, n, m⟩
    obtain rfl : x = (f.eta chi, 0) := by simpa [lg, eq_comm] using r.1
    obtain rfl : x' = (f.eta chi, 0) := by simpa [lg, eq_comm] using r'.1
    have n := n.resolve_left (by simp)
    simp only [id] at m
    rcases val t r.2 with u | u | u <;> rcases val t' r'.2 with v | v | v <;> grind

open Classical in
/-- That ledger arises in a run, with its two slots under any two allowed sets k 0 and k 1. A tree of depth 3 asks for
the matrix and then for two record challenges, and on its trace the ledger meets the conditions of `supply_rom` and
`no_burn_bound`. -/
theorem run (f : FixedCode Key (Fin 32) K V E N) (e : E ≃ N × (Fin 10 → K)) (he : ∀ x, f.eta x = (e x).1)
    (G : Program) (v₁ v₂ : ℕ) (l₁ : v₁ < 2 ^ 52) (l₂ : v₂ < 2 ^ 52) (k : Fin 2 → Par) :
    let t : DT (Option (Fin 2)) Answer :=
      .query none fun _ => .query (some 0) fun _ => .query (some 1) fun _ => .leaf
    ∃ (O : Option (Fin 2) → Answer)
      (C : List (Option (Fin 2) × Answer) → Fin 2 → Before Par Key Key Key (Fin 32) (Fin 32) K V E N)
      (w : Ledger f G (O none).1 2), t.depthLE 3 ∧ Stable some C ∧ (∀ l d, (C l d).par = k d) ∧
      (∀ l d, (C l d).outs.card ≤ 2 * 2 ^ (C l d).par.val ∧ (C l d).window.card ≤ 2 ^ 20 ∧
        (C l d).bases.card ≤ 2 * 2 ^ (C l d).par.val) ∧
      lg (tr O t []) none = some (O none) ∧ w.net 1 = v₁ ∧ w.dummy (1, 0) = false ∧ w.pool = v₂ ∧
      ∀ j, ∃ u, w.Asked some valid (·.2.1) C (tr O t []) j j u ∧ w.Listed (·.2.2.1) (C (tr O t []) j) j u := by
  intro t
  obtain ⟨R, w, -, -, -, a, b, -, c, W, d, g, h, -⟩ := ledger f e he G v₁ v₂ l₁ l₂
  have two : ∀ {A : Type} [DecidableEq A] (u : Fin 2 → A) (n : ℕ), (univ.image u).card ≤ 2 * 2 ^ n := fun u n =>
    card_image_le.trans (by have := Nat.one_le_two_pow (n := n); simp only [card_univ, Fintype.card_fin]; omega)
  refine ⟨fun _ => (R, w.chi 0, w.eta' 0, ⟨0, by norm_num⟩),
    fun _ j => ⟨k j, G, R, univ.image fun b => w.out (j, b), W, univ.image fun b => w.base (j, b)⟩,
    w, fun _ _ _ => trivial, fun _ _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => ⟨two _ _, d.trans (by norm_num), two _ _⟩, by simp [t, tr, lg], a, b, c,
    fun j => ⟨(R, w.chi 0, w.eta' 0, ⟨0, by norm_num⟩), ⟨by fin_cases j <;> simp [t, tr, lg], Nat.two_pow_pos _,
      (h j).1, rfl, rfl, fun _ => mem_image_of_mem _ (mem_univ _)⟩,
      (h j).2, fun _ => ⟨mem_image_of_mem _ (mem_univ _), g _⟩⟩⟩

/-- The order of the record challenge matters. A payer who knows chi before it commits can inflate the pool under
every program and matrix. It deposits nothing and commits to the amount 0 and any address a'', and its record opens
to any amount v, under keys of its own. -/
theorem early_chi_inflates (f : FixedCode Key (Fin 32) K V E N) (G : Program) (R : Columns) (chi : E) (a'' : V)
    (v : ℕ) (hv : v < 2 ^ 64 - 1) : ∃ (w : Ledger f G R 1) (c : Claims w (Fin 1)), w.chi 0 = chi ∧
      (w.out (c.o 0)).a = a'' ∧ w.pool = 0 ∧ c.v 0 = v ∧ (0 < v → w.Inflated) := by
  classical
  let z : Key × Key × Key := 0
  let a := G.addr f.em R z
  let out : Out K V E := ⟨G.M0 z + f.g ^ v - 1, G.Mp z + chi * ((f.pack (f.g ^ v, a)).1 - (f.pack (1, a'')).1)
    + chi ^ 2 * ((f.pack (f.g ^ v, a)).2 - (f.pack (1, a'')).2), 1, a''⟩
  obtain ⟨T, hT, cT⟩ := exists_subset_card_eq (s := (univ : Finset N).erase (nullifier f G z 1 chi)) (n := 2) (by
    rw [card_erase_of_mem (mem_univ _), card_univ, card_N]; norm_num)
  obtain ⟨b, c, bc, rfl⟩ := card_eq_two.mp cT
  have hb := ne_of_mem_erase (hT (show b ∈ {b, c} by simp))
  have hc := ne_of_mem_erase (hT (show c ∈ {b, c} by simp))
  let w : Ledger f G R 1 :=
    { chi := fun _ => chi, eta' := fun _ => 0, net := fun _ => 0, net_lt := by simp
      out := fun _ => out, val := fun _ => 0, pos := fun o => ![some 1, none] o.2
      val_lt := by simp, out_V := by simp [out]
      pos_inj := by
        rintro ⟨i, j⟩ ⟨i', j'⟩ q
        fin_cases i; fin_cases i'; fin_cases j <;> fin_cases j' <;> simp
      z := fun _ => z, Vv := fun _ => 1, dummy := fun _ => true, nf := fun o => ![b, c] o.2
      dummy_V := by simp, base := fun o => ![b, c] o.2, dummy_nf := by simp, real := by simp
      nf_inj := by
        rintro ⟨i, j⟩ ⟨i', j'⟩
        fin_cases i; fin_cases i'; fin_cases j <;> fin_cases j' <;> simp [bc, bc.symm]
      bal := by simp [out] }
  let cl : Claims w (Fin 1) := ⟨fun _ => (0, 0), fun _ => 1, fun _ => z, fun _ => v, fun _ => rfl, fun _ => hv,
    fun _ => by refine Prod.ext ?_ ?_ <;> simp only [w, out, a, rowy, Out.y] <;> ring,
    fun _ _ _ => Subsingleton.elim _ _, by rintro _ ⟨i, j⟩; fin_cases j; exacts [hb, hc]⟩
  have p0 : w.pool = 0 := by simp [Ledger.pool, w]
  exact ⟨w, cl, rfl, rfl, p0, rfl, fun h => ⟨1, cl, by simpa [p0, cl] using h⟩⟩

/-- The order of the matrix matters. For every matrix there is a program, written afterwards, under which a note is
spent twice while every note commitment binds. Slot 0 deposits 1. Both inputs of slot 1 spend that note, under one
authorization key and two seeds, and 2 leaves the pool. -/
theorem late_program_inflates (f : FixedCode Key (Fin 32) K V E N) (R : Columns) :
    ∃ (G : Program) (w : Ledger f G R 2), (∀ o, ¬ G.BadR f.em f.pack R (w.out o) (w.chi o.1)) ∧
      (∀ b, w.dummy (1, b) = false ∧ Opens f G R (w.out (0, 0)) (w.chi 0) (w.z (1, b)) (w.Vv (1, b))) ∧
      (w.z (1, 0)).2.1 = (w.z (1, 1)).2.1 ∧ w.pool = -1 ∧ w.Inflated := by
  classical
  have g0 : f.g ≠ 0 := fun z => by have := f.order; simp [z] at this
  let G : Program := ⟨fun s => -∑ j, f.em s j • R (.inl j), f.em, fun _ => 0, fun _ => 0,
    fun nk _ => if nk = 0 then 0 else 1⟩
  have ad : ∀ s, G.addr f.em R (s, 0, 0) = 0 := fun s => by simp [Prog.addr, Prog.key, G]
  let out : ℕ → Out K V E := fun v => ⟨0, 0, f.g ^ v, 0⟩
  have d := fun v => bad_r_density f.em G f.pack f.pack_inj R (out v)
  obtain ⟨chi, hchi⟩ := exists_not ((d 1).or (d 0)) (by
    rw [Fintype.card_prod, Fintype.card_prod, card_Key, card_E]; norm_num)
  simp only [not_or] at hchi
  let n0 := nullifier f G (0, 0, 0) 1 chi
  let n1 := nullifier f G (1, 0, 0) 1 chi
  have n01 : n0 ≠ n1 := by
    have : f.em 1 ≠ 0 := fun e => one_ne_zero (f.em_inj (e.trans f.em.map_zero.symm))
    simp [n0, n1, nullifier, G, this]
  obtain ⟨T, hT, cT⟩ := exists_subset_card_eq (s := (univ : Finset N) \ {n0, n1}) (n := 2) (by
    have := card_le_two (a := n0) (b := n1)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_N]
    have : 4 ≤ 2 ^ 256 := by norm_num
    omega)
  obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp cT
  have m : ∀ x ∈ ({a, b} : Finset N), x ≠ n0 ∧ x ≠ n1 := fun x hx => by simpa using hT hx
  have ma := m a (by simp); have mb := m b (by simp)
  let val : Fin 2 × Fin 2 → ℕ := fun o => ![![1, 0], ![0, 0]] o.1 o.2
  let nf : Fin 2 × Fin 2 → N := fun o => ![![a, b], ![n0, n1]] o.1 o.2
  have op : ∀ s, Opens f G R (out 1) chi (s, 0, 0) f.g := fun s => by simp [Opens, Out.y, ad, out, G]
  let w : Ledger f G R 2 :=
    { chi := fun _ => chi, eta' := fun _ => 0, net := ![-1, 2]
      net_lt := by intro j; fin_cases j <;> simp
      out := fun o => out (val o), val := val
      pos := fun o => ![![some 1, none], ![none, none]] o.1 o.2
      val_lt := by rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [val]
      out_V := fun _ => rfl
      pos_inj := by
        rintro ⟨i, j⟩ ⟨i', j'⟩ q
        fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp
      z := fun o => (![0, 1] o.2, 0, 0), Vv := fun o => ![1, f.g] o.1
      dummy := fun o => ![true, false] o.1, nf := nf
      dummy_V := by rintro ⟨i, j⟩; fin_cases i <;> simp
      base := nf
      dummy_nf := by simp
      real := by
        rintro ⟨i, j⟩ h
        fin_cases i <;> simp at h
        fin_cases j
        exacts [⟨(0, 0), 1, rfl, op 0, rfl⟩, ⟨(0, 0), 1, rfl, op 1, rfl⟩]
      nf_inj := by
        rintro ⟨i, j⟩ ⟨i', j'⟩
        fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
          simp [nf, ab, ab.symm, ma.1, ma.2, mb.1, mb.2, ma.1.symm, ma.2.symm, mb.1.symm, mb.2.symm, n01, n01.symm]
      bal := by
        intro j
        fin_cases j <;> simp [out, val, g0, sq, zpow_two] }
  have p : w.pool = -1 := by simp [Ledger.pool, w]
  refine ⟨G, w, ?_, fun b => ⟨rfl, op _⟩, rfl, p, 0, ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, (·.elim0), (·.elim0), (·.elim0),
    (·.elim0), (·.elim0)⟩, by simp [p]⟩
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  exacts [hchi.1, hchi.2, hchi.2, hchi.2]

/-- The order of eta' matters. Whoever knows eta' before it commits can aim a dummy at a note, under every program
and matrix. Slot 0 makes a note for the keys z, and a dummy input of slot 1 shows its nullifier. -/
theorem early_eta_burns (f : FixedCode Key (Fin 32) K V E N) (G : Program) (R : Columns) (chi : E) (eta' : N)
    (z : Key × Key × Key) : ∃ w : Ledger f G R 2, (∀ j, w.chi j = chi ∧ w.eta' j = eta') ∧ w.val (0, 0) = 1 ∧
      w.pos (0, 0) = some 1 ∧ Opens f G R (w.out (0, 0)) chi z (f.g ^ 1) ∧
      w.dummy (1, 0) = true ∧ w.nf (1, 0) = nullifier f G z 1 chi ∧ w.Harmed := by
  classical
  have g0 : f.g ≠ 0 := fun z => by have := f.order; simp [z] at this
  let n := nullifier f G z 1 chi
  obtain ⟨T, hT, cT⟩ := exists_subset_card_eq (s := (univ : Finset N).erase n) (n := 3) (by
    rw [card_erase_of_mem (mem_univ _), card_univ, card_N]; norm_num)
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.mp cT
  have ha := ne_of_mem_erase (hT (show a ∈ {a, b, c} by simp))
  have hb := ne_of_mem_erase (hT (show b ∈ {a, b, c} by simp))
  have hc := ne_of_mem_erase (hT (show c ∈ {a, b, c} by simp))
  let val : Fin 2 × Fin 2 → ℕ := fun o => ![![1, 0], ![0, 0]] o.1 o.2
  let nf : Fin 2 × Fin 2 → N := fun o => ![![a, b], ![n, c]] o.1 o.2
  let w : Ledger f G R 2 :=
    { chi := fun _ => chi, eta' := fun _ => eta', net := ![-1, 0]
      net_lt := by intro j; fin_cases j <;> simp
      out := fun o => ⟨G.M0 z, G.Mp z, f.g ^ val o, G.addr f.em R z⟩, val := val
      pos := fun o => ![![some 1, none], ![none, none]] o.1 o.2
      val_lt := by rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [val]
      out_V := fun _ => rfl
      pos_inj := by
        rintro ⟨i, j⟩ ⟨i', j'⟩ q
        fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp
      z := fun _ => 0, Vv := fun _ => 1, dummy := fun _ => true, nf := nf
      dummy_V := by simp, base := fun o => nf o - eta', dummy_nf := by simp, real := by simp
      nf_inj := by
        rintro ⟨i, j⟩ ⟨i', j'⟩
        fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
          simp [nf, ab, ac, bc, ab.symm, ac.symm, bc.symm, ha, hb, hc, ha.symm, hb.symm, hc.symm]
      bal := by
        intro j
        fin_cases j <;> simp [val, g0] }
  exact ⟨w, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, (0, 0), 1, z, _, rfl, rfl, .inr ⟨(1, 0), rfl, .inl rfl⟩⟩
end P1
end GrayBox
#print axioms GrayBox.P1.terms
#print axioms GrayBox.P1.fixed_code
#print axioms GrayBox.P1.answers
#print axioms GrayBox.P1.no_burn_bound
#print axioms GrayBox.P1.ledger
#print axioms GrayBox.P1.run
#print axioms GrayBox.P1.early_chi_inflates
#print axioms GrayBox.P1.late_program_inflates
#print axioms GrayBox.P1.early_eta_burns
