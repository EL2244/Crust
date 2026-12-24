import Verifier.ProofLayers.HashLogDatabase
import Verifier.BinaryFieldArithmetic
import BackEndCommonLemmas
/-! Coins: readers of a cell see distinct bits of it, so what they decode is uniform. -/
set_option linter.deprecated false
namespace TerminalVerifier
open SampledLists
open UniformProbability (Pr Pr_mono Pr_false)
def Co.byte (c : Co) (k : ℕ) : UInt64 := if k < 16 then by8 ⟨c.one.toArray⟩ k else by8 (c.half ((k - 16) / 512)) ((k - 16) % 512)
def Co.sb (c : Co) (k : ℕ) : Bool := (c.byte (k / 8)).toNat.testBit (k % 8)
theorem ob_lt' (f i) : ∀ n, ob f i n < 2 ^ n
  | 0 => one_pos
  | n + 1 => by have := ob_lt' f i n; rw [ob, pow_succ]; cases f (i + n) <;> simp <;> omega
theorem ob_bit (f i) : ∀ n j, j < n → (ob f i n).testBit j = f (i + j)
  | n + 1, j, l => by
    rw [ob, add_comm, Nat.testBit_two_pow_mul_add _ (ob_lt' f i n)]; split
    · exact ob_bit f i n j ‹_›
    · obtain rfl : j = n := by omega
      cases f (i + j) <;> simp
theorem by8_vec {n} (v : Vector UInt8 n) {i} (h : i < n) : (by8 ⟨v.toArray⟩ i).toNat = v[i].toNat := by
  rw [by8, dif_pos (by simpa [ByteArray.size])]; exact UInt8.toNat_toUInt64 _
theorem byte_more (c : Co) (h : Fin 131070) (i : Fin 512) : (c.byte (16 + 512 * h + i)).toNat = (c.more h)[i].toNat := by
  rw [Co.byte, if_neg (by omega), show (16 + 512 * h.1 + i - 16) / 512 = h by omega, show (16 + 512 * h.1 + i - 16) % 512 = i by omega, Co.half, dif_pos h.2, by8_vec _ i.2]; rfl
@[irreducible] def NB : ℕ := 536862848
theorem sb_bij : Function.Bijective fun c : Co => (fun k : Fin NB => c.sb k, c.pad) := by
  refine ⟨fun c d h => ?_, fun ⟨f, p⟩ => ?_⟩
  · obtain ⟨h, e⟩ := Prod.mk.inj h
    have k : ∀ k < 67107856, (c.byte k).toNat = (d.byte k).toNat := fun k l => Nat.eq_of_testBit_eq fun j => by
      by_cases u : j < 8
      · simpa [Co.sb, Nat.mul_add_div, Nat.div_eq_of_lt u, Nat.mod_eq_of_lt u] using congrFun h ⟨8 * k + j, by unfold NB; omega⟩
      have : ∀ c : Co, (c.byte k).toNat.testBit j = false := fun c => Nat.testBit_lt_two_pow (lt_of_lt_of_le (b := 2 ^ 8)
        (by unfold Co.byte; split <;> exact by8_lt ..) (Nat.pow_le_pow_right two_pos (by omega)))
      rw [this, this]
    have e1 : c.one = d.one := Vector.ext fun i l => UInt8.toNat_inj.1 (by simpa only [Co.byte, l, ite_true, by8_vec _ l] using k i (by omega))
    have e2 : c.more = d.more := funext fun h => Vector.ext fun i l => UInt8.toNat_inj.1 ((byte_more c h ⟨i, l⟩).symm.trans ((k _ (by dsimp only; omega)).trans (byte_more d h ⟨i, l⟩)))
    cases c; cases d; congr
  · let g := fun k => UInt8.ofNat (ob (fun j => if h : j < NB then f ⟨j, h⟩ else false) (8 * k) 8)
    refine ⟨⟨p, .ofFn fun i => g i, fun h => .ofFn fun i => g (16 + 512 * h + i)⟩, Prod.ext (funext fun k => ?_) rfl⟩
    have l : k.1 < 536862848 := k.2.trans_eq (by unfold NB; rfl)
    have : (g (k / 8)).toNat.testBit (k % 8) = f k := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (ob_lt' ..), ob_bit _ _ _ _ (by omega)]; simp [Nat.div_add_mod]
    refine .trans (congrArg (Nat.testBit · _) ?_) this
    by_cases u : k.1 / 8 < 16
    · rw [Co.byte, if_pos u, by8_vec _ u, Vector.getElem_ofFn]
    · rw [show k.1 / 8 = 16 + 512 * (⟨(k / 8 - 16) / 512, by omega⟩ : Fin 131070) + (⟨(k / 8 - 16) % 512, by omega⟩ : Fin 512) by dsimp only; omega, byte_more]; simp
theorem Pr_res {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {q : J → I} (i : q.Injective) (p : (J → Bool) → Prop) :
    Pr (fun y : I → Bool => p fun j => y (q j)) ≤ Pr p := by
  classical
  exact (Pr_equiv ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range q) fun _ => Bool).trans (((Equiv.ofInjective q i).symm.arrowCongr (.refl _)).prodCongr (.refl _)))
    fun y => p y.1).le.trans (TerminalLayers.Pr_fst p)
theorem Pr_sb {J : Type} [Fintype J] [DecidableEq J] {pos : J → ℕ} (i : pos.Injective) (h : ∀ j, pos j < NB) (p : (J → Bool) → Prop) :
    Pr (fun c : Co => p fun j => c.sb (pos j)) ≤ Pr p :=
  (Bal.pr ⟨_, inferInstance, ⟨0⟩, _, sb_bij⟩ fun y : Fin NB → Bool => p fun j => y ⟨_, h j⟩).le.trans (Pr_res (fun _ _ e => i (congrArg Fin.val e)) p)
/-- the r bytes left in the buffer are those from a on; g = next group -/
structure Cur where (a r g : ℕ)
def Cur.Ok (c : Cur) (n : ℕ) : Prop := c.a + c.r ≤ 16 + 1024 * c.g ∧ c.r ≤ 1024 ∧ 16 + 1024 * c.g + n ≤ 67000000 + c.r
def Rep (x : Xof) (c : Cur) : Prop := x.g = c.g ∧ x.buf.size = x.pos + c.r ∧ ∀ i < c.r, by8 x.buf (x.pos + i) = x.co.byte (c.a + i)
/-- p uses up at most n bytes, and dec reads distinct fresh bits off its value -/
def Uni {α J : Type} (p : X α) (n : ℕ) (dec : α → J → Bool) : Prop := ∀ (c : Cur) m, c.Ok (n + m) → ∃ (c' : Cur) (pos : J → ℕ), c'.Ok m ∧ c.a ≤ c'.a ∧ pos.Injective ∧
  (∀ j, 8 * c.a ≤ pos j ∧ pos j < 8 * c'.a) ∧ ∀ x, Rep x c → (p x).2.co = x.co ∧ Rep (p x).2 c' ∧ ∀ j, dec (p x).1 j = x.co.sb (pos j)
variable {α β J K : Type}
theorem Uni.pr [Fintype J] [DecidableEq J] {p : X α} {n dec} (u : Uni p n dec) (h : n ≤ 67000000) (P : (J → Bool) → Prop) : Pr (fun c : Co => P (dec (p c.xof).1)) ≤ Pr P := by
  obtain ⟨c, pos, a, -, i, b, d⟩ := u ⟨0, 16, 0⟩ 0 (by simp [Cur.Ok]; omega)
  refine (Pr_mono fun y e => ?_).trans (Pr_sb i (fun j => by have := b j; unfold NB; unfold Cur.Ok at a; omega) P)
  rwa [funext (d y.xof ⟨rfl, by simp [Co.xof, ByteArray.size], fun i l => (if_pos (by simpa using l)).symm⟩).2.2] at e
theorem Uni.bind {p : X α} {q : X β} {n m d} {e : β → K → Bool} {γ} {f : α → β → γ} {g : γ → J ⊕ K → Bool} (u : Uni p n d) (v : Uni q m e)
    (h : ∀ a b, g (f a b) = Sum.elim (d a) (e b)) : Uni (p >>= fun a => f a <$> q) (n + m) g := fun c k o => by
  obtain ⟨c1, s, o1, a1, i1, b1, d1⟩ := u c (m + k) (by rwa [← add_assoc]); obtain ⟨c2, t, o2, a2, i2, b2, d2⟩ := v c1 k o1
  refine ⟨c2, Sum.elim s t, o2, a1.trans a2, i1.sumElim i2 fun j l => by have := b1 j; have := b2 l; omega, ?_, fun x r => ?_⟩
  · rintro (j | j); exacts [by have := b1 j; dsimp; omega, by have := b2 j; dsimp; omega]
  obtain ⟨x1, x2, x3⟩ := d1 x r; obtain ⟨y1, y2, y3⟩ := d2 _ x2
  refine ⟨y1.trans x1, y2, fun j => (congrFun (h (p x).1 (q (p x).2).1) j).trans ?_⟩
  cases j; exacts [x3 _, x1 ▸ y3 _]
/-- change of value and of index -/
theorem Uni.comp {p : X α} {q : X β} {n m d} {e : β → K → Bool} (u : Uni p n d) (l : n ≤ m) {i : K → J} (hi : i.Injective)
    (h : ∀ x, (q x).2 = (p x).2 ∧ ∀ k, e (q x).1 k = d (p x).1 (i k)) : Uni q m e := fun c k o =>
  have ⟨c1, s, o1, a1, i1, b1, d1⟩ := u c k (by unfold Cur.Ok at *; omega)
  ⟨c1, s ∘ i, o1, a1, i1.comp hi, fun _ => b1 _, fun x r => (h x).1 ▸ ⟨(d1 x r).1, (d1 x r).2.1, fun j => ((h x).2 j).trans ((d1 x r).2.2 _)⟩⟩
theorem many_succ (n) (p : X α) : X.many (n + 1) p = X.many n p >>= fun a => a.push <$> p := by
  simp [X.many, Array.mapM_eq_mapM_toList, List.range_succ]
theorem many_zero (p : X α) (x) : X.many 0 p x = (#[], x) := by rw [X.many, Array.mapM_eq_mapM_toList]; rfl
theorem many_size (p : X α) : ∀ n x, (X.many n p x).1.size = n
  | 0, _ => by rw [many_zero]; rfl
  | n + 1, x => by rw [many_succ]; exact (Array.size_push _).trans (congrArg (· + 1) (many_size p n x))
theorem Uni.many [Inhabited α] {p : X α} {m} {d : α → J → Bool} (u : Uni p m d) : ∀ n, Uni (X.many n p) (n * m) fun a (j : Fin n × J) => d a[j.1.1]! j.2
  | 0 => fun c k o => ⟨c, fun j => j.1.elim0, by simpa using o, le_rfl, fun j => j.1.elim0, fun j => j.1.elim0, fun x r => by
    rw [many_zero]; exact ⟨rfl, r, fun j => j.1.elim0⟩⟩
  | n + 1 => ((u.many n).bind u (f := Prod.mk) (g := fun y => Sum.elim (fun j : Fin n × J => d y.1[j.1.1]! j.2) (d y.2)) fun _ _ => rfl).comp (Nat.succ_mul ..).ge
    (i := fun j => if h : j.1.1 < n then .inl (⟨_, h⟩, j.2) else .inr j.2) (by
      rintro ⟨a, j⟩ ⟨b, k⟩ e; dsimp only at e; split_ifs at e <;> simp at e <;> ext <;> simp [e]; omega) fun x => by
    rw [many_succ]; refine ⟨rfl, fun j => ?_⟩
    have s := many_size p n x; have := j.1.2
    change d ((X.many n p x).1.push (p (X.many n p x).2).1)[j.1.1]! _ = _
    rw [getElem!_pos _ _ (by simp [s]; omega), Array.getElem_push]
    split_ifs with a b b <;> try omega
    exacts [congrArg (d · j.2) (getElem!_pos (X.many n p x).1 j.1.1 a).symm, rfl]
theorem half_size (c : Co) {h} (l : h < 131070) : (c.half h).size = 512 := by simp [Co.half, l, ByteArray.size]
theorem group_byte (x : Xof) {g} (l : g < 65535) : (x.group g).size = 1024 ∧ ∀ i < 1024, by8 (x.group g) i = x.co.byte (16 + 1024 * g + i) := by
  have a := half_size x.co (show 2 * g < _ by omega); have b := half_size x.co (show 2 * g + 1 < _ by omega)
  have s : (x.co.half (2 * g) ++ x.co.half (2 * g + 1)).size = 1024 := by simp [a, b]
  refine ⟨s, fun i u => ?_⟩
  rw [Co.byte, if_neg (by omega), Xof.group, if_neg (by omega), by8, dif_pos (by omega)]
  by_cases v : i < 512
  · rw [ByteArray.getElem_append_left (by omega), show (16 + 1024 * g + i - 16) / 512 = 2 * g by omega, by8, dif_pos (by omega)]; congr; omega
  · rw [ByteArray.getElem_append_right (by omega), show (16 + 1024 * g + i - 16) / 512 = 2 * g + 1 by omega, by8, dif_pos (by omega)]; congr; omega
theorem uni_get {w} (l : w ≤ 1024) {f : ByteArray → ℕ → α} {d : α → Fin (8 * w) → Bool} (h : ∀ b i j, d (f b i) j = (by8 b (i + j / 8)).toNat.testBit (j % 8)) :
    Uni (X.get w f) (2 * w) d := fun c k o => by
  have sb : ∀ (y : Co) a (j : Fin (8 * w)), y.sb (8 * a + j) = (y.byte (a + j / 8)).toNat.testBit (j % 8) := fun y a j => by simp [Co.sb, Nat.mul_add_div]
  have i : ∀ a : ℕ, Function.Injective fun j : Fin (8 * w) => 8 * a + j.1 := fun _ _ _ e => Fin.ext (Nat.add_left_cancel e)
  unfold Cur.Ok at *
  by_cases e : c.r < w
  · refine ⟨⟨16 + 1024 * c.g + w, 1024 - w, c.g + 1⟩, _, by dsimp only; omega, by dsimp only; omega, i (16 + 1024 * c.g), fun j => by dsimp only; omega, fun x ⟨r1, r2, _⟩ => ?_⟩
    have ⟨s, t⟩ := group_byte x (g := c.g) (by omega)
    rw [X.get, if_pos (by omega), r1]
    exact ⟨rfl, ⟨rfl, by dsimp only; omega, fun i u => (t _ (by dsimp only at u ⊢; omega)).trans (by rw [add_assoc _ w])⟩, fun j => by rw [h, sb, zero_add, t _ (by omega)]⟩
  · refine ⟨⟨c.a + w, c.r - w, c.g⟩, _, by dsimp only; omega, by dsimp only; omega, i c.a, fun j => by dsimp only; omega, fun x ⟨r1, r2, t⟩ => ?_⟩
    rw [X.get, if_neg (by omega)]
    exact ⟨rfl, ⟨r1, by dsimp only; omega, fun i u => by simpa only [add_assoc] using t (w + i) (by dsimp only at u; omega)⟩, fun j => by rw [h, sb, t _ (by omega)]⟩
theorem u32_bit (b i) {j} (l : j < 32) : (u32 b i).toNat.testBit j = (by8 b (i + j / 8)).toNat.testBit (j % 8) := by
  have := by8_lt b i; have := by8_lt b (i + 1); have := by8_lt b (i + 2); rw [u32_nat]
  interval_cases j <;> simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, add_zero, decide_eq_decide] <;> omega
theorem u64_bit (b i) {j} (l : j < 64) : (u64 b i).toNat.testBit j = (by8 b (i + j / 8)).toNat.testBit (j % 8) := by
  rw [u64_nat, add_comm, show 4294967296 = 2 ^ 32 from rfl, Nat.testBit_two_pow_mul_add _ (u32_lt b i)]; split
  · exact u32_bit _ _ ‹_›
  · rw [u32_bit _ _ (by omega), show i + 4 + (j - 32) / 8 = i + j / 8 by omega, show (j - 32) % 8 = j % 8 by omega]
theorem F_nat (a : F) : a.toNat = 2 ^ 64 * a.hi.toNat + a.lo.toNat := by
  unfold F.toNat; generalize 64 = k; rw [Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm]
theorem u128_bit (b i) {j} (l : j < 128) : (u128 b i).toNat.testBit j = (by8 b (i + j / 8)).toNat.testBit (j % 8) := by
  rw [F_nat, Nat.testBit_two_pow_mul_add _ (UInt64.toNat_lt _)]; split
  · exact u64_bit _ _ ‹_›
  · rw [u128, u64_bit _ _ (by omega), show i + 8 + (j - 64) / 8 = i + j / 8 by omega, show (j - 64) % 8 = j % 8 by omega]
theorem uni_u32 : Uni X.u32 8 fun a (j : Fin 32) => a.toNat.testBit j := uni_get (w := 4) (by omega) fun b i j => u32_bit b i j.2
theorem uni_u64 : Uni X.u64 16 fun a (j : Fin 64) => a.toNat.testBit j := uni_get (w := 8) (by omega) fun b i j => u64_bit b i j.2
theorem uni_f : Uni X.f 32 fun a (j : Fin 128) => a.toNat.testBit j := uni_get (w := 16) (by omega) fun b i j => u128_bit b i j.2
/-- skip, with the first halves of the reserved groups as its value -/
theorem uni_skip (n) : Uni (fun x => (fun k => x.group ((X.skip n x).1 + k) 1, (X.skip n x).2)) (1024 * n + 1024)
    fun a (j : Fin n × Fin 32 × Fin 128) => (u128 (a j.1) (16 * j.2.1)).toNat.testBit j.2.2 := fun c k o => by
  unfold Cur.Ok at *
  refine ⟨⟨16 + 1024 * (c.g + n), 0, c.g + n⟩, fun j => 8 * (16 + 1024 * (c.g + j.1) + 16 * j.2.1) + j.2.2, by dsimp only; omega, by dsimp only; omega,
    fun a b e => by dsimp only at e; ext <;> omega, fun j => by dsimp only; omega, fun x ⟨r1, _⟩ => ⟨rfl, ⟨congrArg (· + n) r1, rfl, nofun⟩, fun j => ?_⟩⟩
  dsimp only; rw [u128_bit _ _ j.2.2.2, Co.sb, Co.byte, if_neg (by omega), ← r1]; change (by8 (x.co.half (2 * (x.g + j.1))) _).toNat.testBit _ = _
  exact congrArg₂ _ (congrArg _ (congrArg₂ _ (congrArg _ (by omega)) (by omega))) (by omega)
end TerminalVerifier
#print axioms TerminalVerifier.Uni.pr
#print axioms TerminalVerifier.uni_skip
