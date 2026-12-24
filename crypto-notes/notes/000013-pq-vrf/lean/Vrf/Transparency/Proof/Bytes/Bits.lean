import Vrf.Transparency.Statement.Bytes.Claims
import Vrf.Vole.Sound.Proof.Ok
import Vrf.Vole.Rounds.Proof.Shares
/-! # Numbers, their bits, and maps that keep the uniform law -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Finset Function Rounds
open Fintype (card)

theorem bit_inj {x y i j : ℕ} : bit x i = bit y j ↔ x.testBit i = y.testBit j := by
  unfold bit; cases x.testBit i <;> cases y.testBit j <;> simp
theorem eq_of_bit {x y : ℕ} (h : ∀ i, bit x i = bit y i) : x = y := Nat.eq_of_testBit_eq fun i => bit_inj.1 (h i)
theorem bit_cases : ∀ v : F2, v = 0 ∨ v = 1 := by decide
section Numb
variable {ι : Type} [Fintype ι] {pos : ι → ℕ} (h : pos.Injective) (b : Bits ι)
include h
theorem testBit_numb (i : ℕ) : (numb pos b).testBit i ↔ ∃ k, pos k = i ∧ b k = 1 := by
  have : numb pos b = ∑ i ∈ (univ.filter fun k => b k = 1).image pos, 2 ^ i := by
    rw [sum_image fun _ _ _ _ e => h e, numb, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    rcases bit_cases (b k) with e | e <;> simp [e, ZMod.val_one]
  rw [this, ← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow]
  simp [and_comm]
theorem bit_numb (k : ι) : bit (numb pos b) (pos k) = b k := by
  have := testBit_numb h b (pos k)
  simp only [h.eq_iff, exists_eq_left] at this
  simp only [bit, this]
  rcases bit_cases (b k) with e | e <;> simp [e]
theorem bits_numb : bits pos (numb pos b) = b := funext (bit_numb h b)
theorem numb_injective : Injective (numb pos : Bits ι → ℕ) := fun a b e => by rw [← bits_numb h a, e, bits_numb h]
theorem numb_lt {n : ℕ} (l : ∀ k, pos k < n) : numb pos b < 2 ^ n := Nat.lt_pow_two_of_testBit _ fun i hi => by
  rw [← Bool.not_eq_true, testBit_numb h]; rintro ⟨k, rfl, -⟩; exact (l k).not_ge hi
omit b in
theorem numb_bits {n : ℕ} (onto : ∀ i < n, ∃ k, pos k = i) (l : ∀ k, pos k < n) (x : ℕ) : numb pos (bits pos x) = x % 2 ^ n :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Bool.eq_iff_iff, testBit_numb h, Nat.testBit_mod_two_pow]
    have (k : ι) : bits pos x k = 1 ↔ x.testBit (pos k) := by simp [bits, bit]
    simp only [this, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rintro ⟨k, rfl, a⟩; exact ⟨l k, a⟩, fun ⟨a, b⟩ => let ⟨k, e⟩ := onto i a; ⟨k, e, e ▸ b⟩⟩
end Numb
theorem bit_mod {x n i : ℕ} (h : i < n) : bit (x % 2 ^ n) i = bit x i := by simp [bit, Nat.testBit_mod_two_pow, h]
theorem bits_mod {ι : Type} {pos : ι → ℕ} {n : ℕ} (l : ∀ k, pos k < n) (x : ℕ) : bits pos (x % 2 ^ n) = bits pos x :=
  funext fun k => bit_mod (l k)
theorem bit_field {x a n i : ℕ} (h : i < n) : bit (field x a n) i = bit x (a + i) := by
  simp [bit, field, Nat.testBit_mod_two_pow, h, Nat.testBit_div_two_pow, add_comm]
theorem field_lt (x a n : ℕ) : field x a n < 2 ^ n := Nat.mod_lt _ (by positivity)
theorem field_mod {x a n m : ℕ} (h : a + n ≤ m) : field (x % 2 ^ m) a n = field x a n := Nat.eq_of_testBit_eq fun i => by
  by_cases c : i < n <;> simp [field, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, c]; omega
theorem field_zero (x n : ℕ) : field x 0 n = x % 2 ^ n := by simp [field]
theorem number_le {n k : ℕ} (h : k < 256 ^ n) : number (le n k) = k := by
  induction n generalizing k with
  | zero => simp_all [le, number]
  | succ n ih =>
    have : le (n + 1) k = Fin.ofNat 256 k :: le n (k / 256) := by
      simp [le, List.range_succ_eq_map, Nat.div_div_eq_div_mul, pow_succ']
    have e := ih (k := k / 256) (by rw [pow_succ] at h; omega)
    rw [this]; simp only [number, List.map_cons, Nat.ofDigits_cons, Fin.val_ofNat] at e ⊢; rw [e]; omega
@[simp] theorem length_le (n k : ℕ) : (le n k).length = n := by simp [le]
theorem place320 : Injective fun b : Fin 5 × ZMod 64 => 64 * b.1.val + b.2.val := fun a b e => by
  have := ZMod.val_lt a.2; have := ZMod.val_lt b.2
  exact Prod.ext (Fin.ext (by simp only at e; omega)) (ZMod.val_injective _ (by simp only at e; omega))
theorem num320_injective : Injective num320 := fun a b e =>
  F320.lanes.injective (funext₂ fun i j => congrFun (numb_injective place320 e) (i, j))
theorem num320_lt2 (a : F320) : num320 a < 256 ^ 40 :=
  (numb_lt place320 _ (n := 320) fun k => by have := ZMod.val_lt k.2; have := k.1.2; omega).trans_eq (pow_mul 2 8 40)
theorem pair_inj2 {p p' : Pub} (h : p.pair = p'.pair) : p.odd = p'.odd ∧ p.seed = p'.seed ∧ p.c = p'.c := by
  obtain ⟨a, b⟩ := Prod.mk.inj h
  refine ⟨?_, Fin.ext ?_, num320_injective b⟩ <;> cases e : p.odd <;> cases e' : p'.odd <;> simp_all <;> omega

/-! ## Even maps -/
variable {α β γ ι κ : Type} [Fintype α] [Fintype β] [Fintype γ]
/-- Each value has the same share. -/
def Even (f : α → β) : Prop := ∀ E : β → Prop, frac (fun a => E (f a)) = frac E
theorem Even.comp {f : α → β} {g : β → γ} (a : Even g) (b : Even f) : Even (g ∘ f) := fun E => (b _).trans (a E)
theorem Even.equiv (e : α ≃ β) : Even e := frac_equiv e
theorem Even.bij {f : α → β} (h : Bijective f) : Even f := .equiv (.ofBijective f h)
theorem Even.congr {f g : α → β} (a : Even f) (h : ∀ x, g x = f x) : Even g := (funext h : g = f) ▸ a
theorem frac_point (b : β) : frac (· = b) = 1 / card β := by
  rw [frac_eq_card, show #{ω | ω = b} = 1 from card_eq_one.2 ⟨b, by ext; simp⟩]; simp
theorem Even.of_points {f : α → β} (h : ∀ b, frac (f · = b) = 1 / card β) : Even f := fun E => by
  have k {δ : Type} [Fintype δ] (g : δ → β) := frac_mem (univ.filter E) g
  simp only [mem_filter, mem_univ, true_and] at k
  refine (k f).trans (.trans ?_ (k id).symm); simp only [h, id, frac_point]
theorem Even.pi [Fintype ι] [i : Fintype (ι → α)] [j : Fintype (ι → β)] {f : α → β} (a : Even f) : Even fun (x : ι → α) i => f (x i) := .of_points fun b => by
  rw [frac_inst i Pi.instFintype, ← frac_point b, frac_inst j Pi.instFintype]
  simp only [funext_iff]
  rw [frac_pi fun i x => f x = b i, frac_pi fun i x => x = b i]
  exact prod_congr rfl fun i _ => a (· = b i)
theorem Even.pick [Fintype ι] [Fintype κ] [Nonempty α] [Fintype (ι → α)] [Fintype (κ → α)] {e : κ → ι} (he : Injective e) :
    Even fun (x : ι → α) k => x (e k) := fun E => by
  let U : Finset ι := univ.map ⟨e, he⟩
  let q : κ ≃ U := (Equiv.ofInjective e he).trans (.subtypeEquivRight fun i => by simp [U])
  have := frac_restrict U fun y : U → α => E fun k => y (q k)
  rw [frac_inst _ Pi.instFintype]
  refine this.trans ?_
  exact frac_equiv (q.symm.arrowCongr (.refl α)) E
theorem even_all (n : ℕ) : Bijective fun x : Fin (2 ^ n) => (bits Fin.val x : Bits (Fin n)) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => Fin.ext <| by
    have k (x : Fin (2 ^ n)) := numb_bits (Fin.val_injective (n := n)) (fun i h => ⟨⟨i, h⟩, rfl⟩) Fin.is_lt x
    rw [← Nat.mod_eq_of_lt a.2, ← k, ← Nat.mod_eq_of_lt b.2, ← k]; exact congrArg _ e, by simp⟩
theorem even_bits [Fintype ι] [Fintype (Bits ι)] {pos : ι → ℕ} (h : pos.Injective) {n : ℕ} (l : ∀ k, pos k < n) :
    Even fun x : Fin (2 ^ n) => bits pos x :=
  (Even.pick (e := fun k => (⟨pos k, l k⟩ : Fin n)) fun _ _ e => h (congrArg Fin.val e)).comp (.bij (even_all n))
theorem even_field {a n cap : ℕ} (h : a + n ≤ cap) : Even fun x : Fin (2 ^ cap) => word n (field x a n) := by
  refine ((Even.equiv (Equiv.ofBijective _ (even_all n)).symm).comp
    (even_bits (pos := fun i : Fin n => a + i) (fun _ _ e => Fin.ext (Nat.add_left_cancel e)) fun k => by omega)).congr fun x => ?_
  refine (Equiv.eq_symm_apply _).2 (funext fun i => ?_)
  simp only [Equiv.ofBijective_apply, bits, word, Fin.val_ofNat, Nat.mod_eq_of_lt (field_lt ..), bit_field i.2]
theorem even_K {a cap : ℕ} (h : a + 128 ≤ cap) : Even fun x : Fin (2 ^ cap) => (Gf.ofWord (field x a 128) : K) :=
  ((Even.equiv Gf.equivFin.symm).comp (even_field h)).congr fun x => Gf.word_injective <| by
    rw [Gf.word_ofWord_of_lt (field_lt ..)]; exact (Nat.mod_eq_of_lt (field_lt ..)).symm
theorem frac_field {a n cap : ℕ} (h : a + n ≤ cap) (d : ℕ) : frac (fun x : Fin (2 ^ cap) => field x a n = d) ≤ 1 / 2 ^ n := by
  refine (frac_mono fun x e => ?_).trans (((even_field h) (· = word n d)).trans (frac_point _)).le |>.trans_eq (by simp)
  exact congrArg (word n) e
theorem chance_frac [Nonempty α] (E : α → Prop) : chance (unif α) E = frac E := (Sound.chance_unif E).trans (portion_eq E)
theorem mean_congr' {δ : Type} {p p' : PMF δ} {f f' : δ → ENNReal} (a : p = p') (b : ∀ x, f x = f' x) : mean p f = mean p' f' := by
  rw [a, funext b]
/-- New points of a cell have independent uniform answers. -/
theorem chance_cell {Z : Type} [Nonempty α] [Fintype ι] [Fintype (ι → α)] {e : ι → Z} (he : Injective e) {l : List Z} (m : ∀ i, e i ∈ l)
    {T : Table fun _ : Z => α} (h : ∀ i, T (e i) = none) (E : (ι → α) → Prop) (d : α) :
    chance (reveal (fun _ => unif α) l T) (fun T' => E fun i => (T' (e i)).getD d) = frac E := by
  have := reveal_fill (ν := fun _ : Z => unif α) (e := fun z : {z // z ∈ l} => z.1) (fun _ => rfl) l.attach T
  rw [List.attach_map_subtype_val] at this
  rw [this, ← Even.pick (e := fun i => (⟨e i, m i⟩ : {z // z ∈ l})) (fun _ _ c => he (congrArg Subtype.val c)) E, ← chance_frac,
    chance_eq, chance_eq, mean_map]
  refine congrArg _ (mean_congr' (by congr; exact Subsingleton.elim _ _) fun g => congrArg (fun y => ind (E y)) (funext fun i => ?_))
  rw [fill_new (e := fun z : {z // z ∈ l} => z.1) Subtype.val_injective (i := ⟨e i, m i⟩) (List.mem_attach ..) (h i)]; rfl
end Vrf.Transparency.Bytes
