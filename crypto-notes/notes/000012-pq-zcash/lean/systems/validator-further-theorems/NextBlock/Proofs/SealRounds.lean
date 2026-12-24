import Validator.ValidatorProofs.Seals
import Validator.ValidatorProofs.FrontTop
/-! Seals have at most 1,600 rounds, whatever is sent. -/
set_option linter.deprecated false
namespace ByteValidator
namespace XP
variable {α β : Type}
/-- Every path has at most n rounds and ends in P. -/
def Rp (P : α → Prop) : XP α → ℕ → Prop
  | pure a, _ => P a
  | fail, _ => True
  | send _ _ k, n => ∀ w, Rp P (k w) n
  | round _ _ _ _ k, n => 0 < n ∧ ∀ c, Rp P (k c) (n - 1)
  | root _ _ k, n => Rp P (k ()) n
  | cols _ _ _ _ _ k, n => ∀ cs, Rp P (k cs) n
variable {P P' : α → Prop} {Q : β → Prop} {e : XP α} {n m : ℕ}
theorem Rp.mono (p : ∀ a, P a → P' a) : ∀ {n m}, n ≤ m → e.Rp P n → e.Rp P' m := by
  induction e with
  | pure => exact fun _ => p _
  | fail => exact fun _ => id
  | send _ _ _ ih | cols _ _ _ _ _ _ ih => exact fun l x w => ih _ l (x w)
  | round _ _ _ _ _ ih => exact fun l x => ⟨x.1.trans_le l, fun c => ih _ (by omega) (x.2 c)⟩
  | root _ _ _ ih => exact ih _
theorem Rp.le (x : e.Rp P n) (l : n ≤ m) : e.Rp P m := x.mono (fun _ => id) l
theorem Rp.bind0 {f : α → XP β} (t : ∀ a, P a → (f a).Rp Q m) : ∀ {n}, e.Rp P n → (e.bind f).Rp Q (n + m) := by
  induction e with
  | pure => exact fun x => (t _ x).le (Nat.le_add_left _ _)
  | fail => exact id
  | send _ _ _ ih | cols _ _ _ _ _ _ ih => exact fun x w => ih _ (x w)
  | round _ _ _ _ _ ih => exact fun x => ⟨x.1.trans_le (Nat.le_add_right _ _), fun c => (ih _ (x.2 c)).le (by have := x.1; omega)⟩
  | root _ _ _ ih => exact ih _
theorem Rp.bind {f : α → XP β} (x : e.Rp P n) (t : ∀ a, P a → (f a).Rp Q m) : (e.bind f).Rp Q (n + m) := bind0 t x
theorem Rp.test {c : Bool} {k} (x : c → (k ()).Rp P n) : (test c k).Rp P n := by unfold XP.test; split; exacts [x ‹_›, trivial]
theorem Rp.rnd {b s f0 f1 k} (x : ∀ c, Rp P (k c) n) : Rp P (round b s f0 f1 k) (n + 1) := ⟨n.succ_pos, x⟩
abbrev Rn (e : XP α) := e.Rp fun _ => True
theorem Rn.fin (x : e.Rn n) (f : α → β) : (e.bind fun a => .pure (f a)).Rn n := x.bind (m := 0) fun _ _ => trivial
theorem rn_sumr (io v) : (sumr io v).Rn 1 := fun _ => .rnd fun _ => trivial
theorem rn_eqr (io r v) : (eqr io r v).Rn 1 := fun _ => .rnd fun _ => trivial
theorem rn_rounds {f} (h : ∀ i v, Rn (f i v) 1) : ∀ n i v, (rounds f n i v).Rn n
  | 0, _, _ => trivial
  | n + 1, _, _ => ((h _ _).bind fun _ _ => (rn_rounds h n _ _).fin _).le (by omega)
end XP
open XP
namespace SealFront
variable {ι : Type}
theorem rp_eqs : ∀ r v, (eqs r v).Rp (·.1.length = r.length) r.length
  | [], _ => rfl
  | _ :: r, _ => Rp.le (n := 1 + (r.length + 0)) ((rn_eqr _ _ _).bind fun _ _ => (rp_eqs r _).bind fun _ e => by exact congrArg (· + 1) e) (by simp [Nat.add_comm])
theorem rn_cross : ∀ k n p v, (cross k n p v).Rn (k + 1)
  | 0, _, _, _ => fun _ => .rnd fun _ => trivial
  | k + 1, _, _, _ => fun _ => .rnd fun _ => (rn_cross k _ _ _).fin _
def len (l : List (Dy ι)) : ℕ := (l.map (·.r.length)).sum
theorem rp_downs (d) : ∀ (l : List (Dy ι)) v, (downs d l v).Rp (len ·.1 = len l) (len l)
  | [], _ => rfl
  | ⟨u, o, r, T, f⟩ :: l, v => Rp.bind (P := (·.1.r.length = r.length)) (by
      rw [down1]; split; exacts [rfl, (rp_eqs r _).bind (m := 0) fun _ => id]) fun _ e => (rp_downs d l _).bind (m := 0) fun _ u => congrArg₂ (· + ·) e u
theorem halv_le (s) : ∀ f n, halvings s f n ≤ f
  | 0, _ => le_rfl
  | f + 1, _ => by rw [halvings]; split; exacts [Nat.zero_le _, Nat.succ_le_succ (halv_le s f _)]
theorem rp_level (d) (l : List (Dy ι)) (v) : (level d l v).Rp (len ·.1 = len l) (len l + 65) := (rp_downs d l v).bind fun s e => .test fun _ => by
  have k : ∀ p : List ℕ, len (s.1.zipIdx.map fun z => {z.1 with off := p[z.2]!}) = len l := fun p => by
    rw [← e, len, len, List.map_map, ← List.zipIdx_map_fst 0 s.1, List.map_map, List.zipIdx_map_fst]; rfl
  split
  exacts [k _, ((rn_cross _ _ _ _).le (Nat.succ_le_succ (halv_le ..))).bind (m := 0) fun _ _ => (by rw [len, List.map_map]; rfl : len _ = _).trans (k _)]
theorem rn_levels : ∀ d (l : List (Dy ι)) v, (levels d l v).Rn (d * (len l + 65))
  | 0, _, _ => trivial
  | d + 1, l, v => ((rp_level d l v).bind fun s e => e ▸ rn_levels d s.1 s.2).le (by rw [Nat.succ_mul]; omega)
theorem rn_front (wd) {gs : List (Grp ι)} (h : gs.length ≤ 4) (L) : (front wd gs L).Rn (965 + L + 1) := by
  unfold front
  refine .test fun c => .rnd fun co => Rp.bind ((rn_levels _ _ _).le ?_) fun _ _ => .test fun _ => (rn_rounds (fun _ _ => rn_sumr _ _) _ _ _).fin _
  · refine Nat.mul_le_mul_left 5 (Nat.add_le_add_right (?_ : _ ≤ 128) 65)
    rw [len, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
    refine (List.sum_le_card_nsmul _ 32 (List.forall_mem_map.2 fun z y => ?_)).trans (by simp; omega)
    have := le_maxL (List.mem_map_of_mem (f := fun g : Grp ι => lg g.its.size) (List.fst_mem_of_mem_zipIdx y))
    have := of_decide_eq_true c
    simp only [Function.comp, Grp.units]
    split <;> simp [Grp.mk1, Function.comp_def]; omega
end SealFront
namespace SealLevels
theorem rn_tower (l) : ∀ d a, (tower l d a).Rn (d * (2 * l + 20))
  | 0, _ => trivial
  | d + 1, _ => have s : ∀ r v, (stage l r v).Rn (l + (9 + 1)) := fun _ _ => (rn_rounds (fun _ _ => rn_eqr _ _ _) _ _ _).bind fun _ _ =>
      (rn_rounds (fun _ _ => rn_sumr _ _) _ _ _).bind fun _ _ => by exact fun _ => .rnd fun _ => trivial
    ((s _ _).bind fun _ _ => (s _ _).bind fun _ _ => rn_tower l d _).le (by rw [Nat.succ_mul d]; omega)
theorem rn_switch : ∀ m e v, (switch m e v).Rn m
  | 0, _, _ => trivial
  | m + 1, _, _ => fun _ => .rnd fun _ => (rn_switch m _ _).fin _
theorem rn_sums (n v) : (XL.sums n v).Rn n := (rn_rounds (fun _ _ => rn_sumr _ _) _ _ _).fin _
theorem rn_folds (L : XL) (co) : ∀ h i m a b v, (L.folds co h i m a b v).Rn (h + 1)
  | 0, _, _, _, _, _ => .rnd fun _ => trivial
  | h + 1, _, _, _, _, _ => .rnd fun _ _ _ => (rn_folds L co h _ _ _ _ _).fin _
theorem rn_levels {top : XL} (t : lg top.w + top.lm ≤ 26) : ∀ l : List XL, (∀ v ∈ l, v.lm ≤ 20) → ∀ j cl m, Rn cl m → (XL.levels top l j cl).Rn (m + 30 * (l.length + 1))
  | [], _, _, _, m, x => Rn.fin (e := top.last _ _) (Rp.le (n := m + (lg top.w + (top.lm + (0 + 1 + 1 + 1))) + 1) (Rp.rnd (b := 0) (s := 0) (f0 := 0) (f1 := 0) fun _ _ => x.bind fun _ _ => (rn_sums _ _).bind fun _ _ =>
      (rn_sums _ _).bind fun _ _ _ => .test fun _ => .rnd fun _ _ => .test fun _ => .rnd fun _ _ => .rnd fun _ _ => .test fun _ => trivial) (by simp; omega)) _
  | v :: l, h, _, _, m, x => Rp.le (n := m + (3 + 1 + (v.lm + (0 + 1) + 1 + (2 + 1 + 30 * (l.length + 1)))) + 1) (Rp.rnd (b := 0) (s := 0) (f0 := 0) (f1 := 0) fun _ _ _ => x.bind fun _ _ _ =>
      (rn_folds _ _ _ _ _ _ _ _).bind fun _ _ => Rp.bind (P := fun _ => True) (fun _ => .rnd fun _ => (rn_sums _ _).bind fun _ _ _ => .test fun _ => .rnd fun _ => trivial) fun _ _ =>
      (rn_levels t l (fun u y => h u (.tail _ y)) _ _ (2 + 1) (by exact Rp.rnd fun _ _ => (rn_switch _ _ _).fin _)).fin _) (by have := h v (.head _); simp; omega)
theorem ents_rn : ∀ E ∈ xents, lg E.J ≤ 21 ∧ lg E.top.w + E.top.lm ≤ 26 ∧ E.ins.length ≤ 2 ∧ ∀ v ∈ E.ins, v.lm ≤ 20 := by decide +kernel
theorem rn_back {s fr} (h : ∀ L ≤ 21, Rn (fr L) 1000) : (back s fr).Rn 1600 := by
  unfold back
  split
  · trivial
  obtain ⟨a, b, c, d⟩ := ents_rn _ (List.mem_of_find?_eq_some ‹_›)
  exact ((rn_levels b _ d _ _ _ ((h _ a).bind fun _ _ => (rn_tower _ _ _).bind fun _ _ => (rn_switch _ _ _).fin _)).fin _).le (by omega)
end SealLevels
theorem rn_ver (fl : Files Lib) (l) : (fl.ver l).Rn 1600 := Rp.test fun _ => SealLevels.rn_back fun L u => (SealFront.rn_front _ (by
  simp only [Files.groups, SealFront.groups, List.length_map, List.length_zipIdx]; exact List.length_filter_le _ _) L).le (by omega)
end ByteValidator
