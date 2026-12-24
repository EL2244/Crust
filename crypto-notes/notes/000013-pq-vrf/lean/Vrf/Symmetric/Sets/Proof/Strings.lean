import Vrf.Symmetric.Sets.Statement.Crate
import Vrf.Symmetric.AnyKey.Proof.AllSets
/-! # The common points on strings -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Vrf.Core Vole Qrom AsconVrf Function Fintype
open Common hiding beside right Block PK
open Cipher (Dg Blk)
variable {In : Type} (bytes : In → Bytes)

theorem readingAll_bijective (z : Joint In) : Bijective (readingAll bytes z) := by
  rcases z with (((_ | _ | _) | ⟨_, _⟩) | (_ | _ | _ | _ | _ | _ | _) | _) | ⟨⟨_, _⟩, _⟩ <;> first | exact bijective_id | exact state_bijective
theorem tau_inj {s s' : Size} (h : s.τ = s'.τ) : s = s' := by cases s <;> cases s' <;> first | rfl | exact absurd h (by decide)
theorem lane_size_inj {s s' : Size} (h : s.lane = s'.lane) : s = s' := by
  have e (s : Size) : s.lane = s.c * (∑ i : Fin s.τ, 2 ^ (Crt.depth s.τ s.b i - 1 + 1)) / 8 := rfl
  rw [e, e] at h
  cases s <;> cases s' <;> first | rfl | exact absurd h (by decide +kernel)
theorem header_inj {s s' : Size} {x x'} (h : header s ++ x = header s' ++ x') : s = s' := by
  have e (s : Size) (x) : ((header s ++ x).drop 4).take 4 = word s.τ := by
    simp only [header, List.cons_append, List.flatMap_cons, List.append_assoc]
    rw [List.drop_left' (length_word _), List.take_left' (length_word _)]
  have b (s : Size) := (s.bounds Unit).2.1
  exact tau_inj (word_inj ((b s).trans_lt (by decide)) ((b s').trans_lt (by decide)) ((e s x).symm.trans ((congrArg (fun y => (y.drop 4).take 4) h).trans (e s' x'))))
theorem addressAll_inj (h : bytes.Injective) {z z' : Joint In} (a : NamedAll z) (b : NamedAll z')
    (e : addressAll bytes z = addressAll bytes z') : z = z' := by
  have k {n} {a b : Fin n → Blk} (e : toK ∘ a = toK ∘ b) : a = b := funext fun i => toK.injective (congrFun e i)
  rcases z with (((_ | _ | _) | ⟨_, _⟩) | (⟨s, t⟩ | _ | ⟨s, _⟩ | ⟨_, _, s, _⟩ | _ | _ | ⟨_, i⟩) | _) | ⟨⟨_, _⟩, _⟩ <;>
    rcases z' with (((_ | _ | _) | ⟨_, _⟩) | (⟨s', t'⟩ | _ | ⟨s', _⟩ | ⟨_, _, s', _⟩ | _ | _ | ⟨_, j⟩) | _) | ⟨⟨_, _⟩, _⟩ <;>
    simp only [addressAll, address, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at e
  · rw [str_injective e]
  · rw [str_injective e]
  · obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_str])
    rw [str_injective c, str_injective d]
  · obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_key])
    rw [key_injective c, h d]
  · obtain rfl := header_inj e
    obtain ⟨c, d, f⟩ := claim_inj bytes h (List.append_cancel_left e)
    have : Stmt.name t = Stmt.name t' := by unfold Stmt.name; rw [c, d, f]
    rw [show t = t' from (Eq.symm a).trans (this.trans b)]
  · obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_str])
    rw [str_injective c, str_injective d]
  · obtain rfl : s = s' := lane_size_inj (List.length_ofFn.symm.trans ((congrArg List.length e).trans List.length_ofFn))
    rw [List.ofFn_injective e]
  · obtain rfl : s = s' := tau_inj (by
      have := congrArg List.length e
      simp only [List.length_append, length_str, weave, length_put] at this
      erw [length_sent, length_sent] at this; simp only [Size.garbled] at this; omega)
    obtain ⟨e, f⟩ := List.append_inj' e ((length_sent ..).trans (length_sent ..).symm)
    obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_str])
    obtain ⟨rfl, rfl, rfl⟩ := sent_inj s In f
    rw [str_injective c, weave_injective d]
  · obtain ⟨e, f⟩ := List.append_inj' e (by simp only [length_elements])
    obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_str])
    rw [str_injective c, k (elements_injective d), k (elements_injective f)]
  · obtain ⟨e, f⟩ := List.append_inj' e (by simp only [length_elements])
    obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_str])
    obtain rfl := k (rev_inj (elements_injective d))
    obtain rfl := toK.injective (congrFun (elements_injective f) 0)
    rw [str_injective c]
  · obtain ⟨c, d⟩ := List.append_inj e (by simp only [length_str])
    rw [str_injective c, show i = j from Fin.ext (word_inj i.2 j.2 d)]
  · rw [e]
  · obtain ⟨rfl, rfl, rfl⟩ := claim_inj bytes h e
    rfl
/-- The points of hashes. -/
abbrev SpotAll (In : Type) := (Hash In ⊕ (sets In).Pt) ⊕ (AsconVrf.PK × In) × Block
abbrev SpotAll.Ans : SpotAll In → Type := Two (Two (AsconVrf.Ans expand In) Sets.Pt.Ans) fun _ => Dg
abbrev SpotAll.law : (w : SpotAll In) → PMF (w.Ans) := Proof.twoLaws (Proof.twoLaws (AsconVrf.law expand In) (fun z => unif z.Ans)) fun _ => unif Dg
def SpotAll.point : SpotAll In → Joint In | .inl (.inl a) => .inl (.inl a) | .inl (.inr a) => .inl (.inr (.inl a)) | .inr o => .inr o
/-- The hash point of a string, and how its answer is written. -/
def siteAll {y} : (z : Joint In) → addressAll bytes z = .inl y → Σ w : SpotAll In, w.Ans → WideHashes y
  | .inl (.inl a), h => ⟨.inl (.inl a), fun v => (h ▸ invFun (readingAll bytes (.inl (.inl a))) v : Wide (.inl y))⟩
  | .inl (.inr (.inl a)), h => ⟨.inl (.inr a), fun v => (h ▸ invFun (readingAll bytes (.inl (.inr (.inl a)))) v : Wide (.inl y))⟩
  | .inl (.inr (.inr _)), h => nomatch h
  | .inr o, h => ⟨.inr o, fun v => (h ▸ invFun (readingAll bytes (.inr o)) v : Wide (.inl y))⟩
theorem siteAll_point {y} (z : Joint In) (h : addressAll bytes z = .inl y) : (siteAll bytes z h).1.point = z := by
  rcases z with (_ | _ | _) | _; exacts [rfl, rfl, (nomatch h), rfl]
theorem siteAll_law {y} (z : Joint In) (h : addressAll bytes z = .inl y) :
    (SpotAll.law (siteAll bytes z h).1).map (siteAll bytes z h).2 = WideHashes.law y := by
  have b := readingAll_bijective bytes z
  rcases z with (((_ | _ | _) | ⟨_, _⟩) | (_ | _ | _ | _ | _ | _ | _) | _) | ⟨⟨_, _⟩, _⟩
  all_goals cases h
  all_goals exact unif_inv b
/-- Where a string is answered. -/
def placeAll (y : Use × Bytes ⊕ Bytes) : Σ t : SpotAll In ⊕ Use × Bytes ⊕ Bytes, Two (SpotAll.Ans) (WideHashes) t → WideHashes y :=
  if h : ∃ z, NamedAll z ∧ addressAll bytes z = .inl y then ⟨.inl (siteAll bytes _ h.choose_spec.2).1, (siteAll bytes _ h.choose_spec.2).2⟩
  else ⟨.inr y, id⟩
theorem placeAll_inj : Injective fun y => (placeAll bytes y).1 := fun y y' e => by
  change (placeAll bytes y).1 = (placeAll bytes y').1 at e
  by_cases h : ∃ z, NamedAll z ∧ addressAll bytes z = .inl y <;> by_cases h' : ∃ z, NamedAll z ∧ addressAll bytes z = .inl y'
  · rw [placeAll, placeAll, dif_pos h, dif_pos h'] at e
    have := congrArg (addressAll bytes <| SpotAll.point ·) (Sum.inl_injective e)
    simp only [siteAll_point, h.choose_spec.2, h'.choose_spec.2] at this
    exact Sum.inl_injective this
  · rw [placeAll, placeAll, dif_pos h, dif_neg h'] at e; cases e
  · rw [placeAll, placeAll, dif_neg h, dif_pos h'] at e; cases e
  · rw [placeAll, placeAll, dif_neg h, dif_neg h'] at e; exact Sum.inr_injective e
theorem via_backAll : Via wideWorld (beside (beside (jointWorld In) (.random fun _ => unif Dg)) (.random (WideHashes.law))) (backAll bytes) := by
  have a : Via (.random (WideHashes.law)) (.random (Proof.twoLaws (SpotAll.law (In := In)) (WideHashes.law))) _ :=
    Via.rename (fun y => (placeAll bytes y).2) (placeAll_inj bytes) fun y => by
      show PMF.map (placeAll bytes y).2 (Proof.twoLaws _ _ (placeAll bytes y).1) = _
      by_cases h : ∃ z, NamedAll z ∧ addressAll bytes z = .inl y
      · rw [show placeAll bytes y = _ from dif_pos h]; exact siteAll_law ..
      · rw [show placeAll bytes y = _ from dif_neg h]; exact PMF.map_id _
  have two {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) :
      Via (.random (Proof.twoLaws ν ν')) (beside (.random ν) (.random ν')) call :=
    (Via.randomTwo ν ν' (fun _ => rfl) fun _ => rfl).back fun _ => via_call ..
  have b := (a.trans (two _ _)).trans (((two _ _).trans ((two _ _).onLeft _)).onLeft _)
  refine ((((b.onLeft ciphers).trans (shift _ _ _)).trans ((shift _ _ _).onLeft _)).trans ((Via.assoc.onLeft _).onLeft _)).congr fun y => ?_
  rcases y with y | c
  · simp only [Proof.onLeft, left, via_via, via_map, via_call]
    by_cases h : ∃ z, NamedAll z ∧ addressAll bytes z = .inl y
    · rw [show placeAll bytes y = _ from dif_pos h, backAll, dif_pos h]
      have e := h.choose_spec.2
      generalize_proofs
      generalize h.choose = z at *
      rcases z with (_ | _ | _) | _
      any_goals simp only [siteAll, Proof.onLeft, left, via_via, via_call, Via.assocMap]
      exact nomatch e
    · rw [show placeAll bytes y = _ from dif_neg h, backAll, dif_neg h]
      simp only [Proof.onLeft, via_call, Core.right, id_map]
  · simp only [Proof.onLeft, left, via_call, backAll, Via.assocMap]
variable {bytes} (hb : bytes.Injective)
include hb
theorem back_layerAll {z : Joint In} (hz : NamedAll z) :
    ((writingAll bytes).layer z).via (backAll bytes) = call (R := Two (Joint.Ans In) (WideHashes)) (.inl z) := by
  refine (via_map ..).trans ((congrArg _ (via_call ..)).trans ?_)
  have key (y) (e : addressAll bytes z = .inl y) : (fun v => readingAll bytes z (e ▸ v)) <$> backAll bytes (.inl y) =
      call (R := Two (Joint.Ans In) (WideHashes)) (.inl z) := by
    have h : ∃ z, NamedAll z ∧ addressAll bytes z = .inl y := ⟨z, hz, e⟩
    rw [backAll, dif_pos h]
    suffices ∀ z' (e' : addressAll bytes z' = .inl y), z' = z → (fun v => readingAll bytes z (e ▸ v)) <$>
        (fun v => (e' ▸ invFun (readingAll bytes z') v : Wide (.inl y))) <$> left (R' := WideHashes) (call z') =
        call (R := Two (Joint.Ans In) (WideHashes)) (.inl z) from
      this _ _ (addressAll_inj bytes hb h.choose_spec.1 hz (h.choose_spec.2.trans e.symm))
    rintro z' e' rfl
    rw [Functor.map_map, left, via_call]
    refine (congrArg (· <$> _) (funext fun v => ?_)).trans (id_map _)
    have cast {a b : Raw} (p : a = b) (p' : b = a) (v : Wide a) : (p' ▸ (p ▸ v : Wide b) : Wide a) = v := by subst p; rfl
    exact (congrArg _ (cast e' e.symm _)).trans (rightInverse_invFun (readingAll_bijective bytes _).2 v)
  rcases z with (((_ | _ | _) | ⟨_, _⟩) | (_ | _ | _ | _ | _ | _ | _) | _) | ⟨⟨_, _⟩, _⟩
  any_goals exact key _ rfl
  exact id_map _
theorem und_all {z : Joint In} (hz : NamedAll z) : (writingAll bytes).Undoes (backAll bytes) (call z) :=
  (congrArg _ (via_call ..)).trans ((back_layerAll hb hz).trans (via_call ..).symm)
abbrev LowAll {α} (p : Nizk.World (AsconVrf.Ans expand In) (sets In).V α) : Prop := (writingAll bytes).Undoes (backAll bytes) (left p)
theorem lowAll_left {α} (p : Prog _ (AsconVrf.Ans expand In) α) : LowAll (bytes := bytes) (left p) := by
  rw [LowAll, left, left, via_via]; exact Writing.Undoes.via p fun x => by rw [via_call]; exact und_all hb trivial
theorem lowAll_run {α} (p) : LowAll (bytes := bytes) (run (α := α) (common In) p) := by
  rw [LowAll, left, run, via_via]
  refine Writing.Undoes.via p fun x => ?_
  rcases x with x | c | c
  exacts [lowAll_left hb (call x), und_all hb (z := .inl (.inr (.inr (.inr c)))) trivial, c.elim]
variable (s : Size)
omit hb in
def there (bytes : In → Bytes) (z : Cipher.Z (P s In)) := Sets.reading (F := sets In) s z <$>
  ((writingAll bytes).layer (.inl (.inr (Sets.spot (F := sets In) s z)))).via (backAll bytes)
omit hb in
def here (z : Cipher.Z (P s In)) := Sets.reading (F := sets In) s z <$>
  call (R := Two (Joint.Ans In) WideHashes) (.inl (.inl (.inr (Sets.spot (F := sets In) s z))))
omit hb in
theorem lowAll_own {α} {p : Prog _ (Cipher.V (P s In)) α} (h : p.via (there s bytes) = p.via (here s)) :
    LowAll (bytes := bytes) (Nizk.own (Sets.inSet (F := sets In) s p)) := by
  simp only [LowAll, Writing.Undoes, Nizk.own, Sets.inSet, left]
  refine (congrArg _ ((congrArg _ ((congrArg _ (via_via ..)).trans (via_via ..))).trans (via_via ..))).trans ((via_via ..).trans
    (.trans ?_ (h.trans (.trans ?_ ((congrArg _ ((congrArg _ (via_via ..)).trans (via_via ..))).trans (via_via ..)).symm))))
  all_goals refine congrArg (Prog.via · p) (funext fun z => ?_); simp only [via_map, via_call, there, here]
theorem offAll (z : Cipher.Z (P s In)) (h : salty z = false) : there s bytes z = here s z :=
  congrArg _ (back_layerAll hb (by rcases z with z | z; (cases z <;> trivial); trivial))
theorem seesAll (t : St In) : Sees (Cipher.ops (P s In)) (there s bytes) (here s) t.name t.name :=
  cipher_sees (offAll hb s) rfl (congrArg _ (back_layerAll hb (z := .inl (.inr (.inl (.salt s t.name)))) rfl))
theorem lowAll_checked (t π) : LowAll (bytes := bytes) (Nizk.own (checked In s t π)) :=
  lowAll_own s (by erw [verify_eq s]; exact verify_via cipher_blind (offAll hb s) (seesAll hb s t) _)
theorem lowAll_piece (t w) : LowAll (bytes := bytes) (Nizk.own (piece In s t w)) := lowAll_own s <| by
  refine (via_bind ..).trans (.trans ?_ (via_bind ..).symm)
  refine congrArg (sample _ >>= ·) (funext fun y => ?_)
  refine .trans ?_ (prove_via cipher_blind (offAll hb s) (x := (t, y.2)) (seesAll hb s t) y.1)
  exact (id_map _).symm.trans (congrArg (· <$> _) (funext fun | none => rfl | some _ => rfl))
theorem lowAll_stmt (pk x y) : LowAll (bytes := bytes) ((jointFrame In).stmt pk x y) :=
  Writing.low_bind (lowAll_run hb _) fun _ => Writing.low_bind (lowAll_left hb _) fun _ => Writing.low_bind (lowAll_left hb _) fun _ => rfl
theorem outerAll (j) {v} (h : LowAll (bytes := bytes) v) : (writingAll bytes).Undoes (backAll bytes) (outer Dg (pure j) v) :=
  Writing.Undoes.bind h fun | none => rfl | some y => (und_all hb (z := .inr (j, y)) trivial).bind fun _ => rfl
theorem faithfulAll : (writingAll bytes).Faithful (backAll bytes) (beside (jointWorld In) (.random fun _ => unif Dg)) wideWorld WideHashes.law := by
  refine ⟨via_backAll bytes, fun | .inr _ => ⟨rfl, one_pos, fun _ => trivial⟩ | .inl _ => by rw [backAll]; split <;> exact ⟨rfl, one_pos, fun _ => trivial⟩,
    fun _ => noDraw_map _ (noDraw_call _), ?_, fun _ _ _ => outerAll hb _ (Writing.low_bind (lowAll_left hb _) fun _ => rfl),
    fun _ _ _ s => Writing.low_bind (lowAll_left hb _) fun _ => Writing.low_bind (lowAll_stmt hb ..) fun _ =>
      Writing.low_bind (lowAll_piece hb s ..) fun _ => rfl,
    fun _ _ π => outerAll hb _ (Writing.low_bind (lowAll_stmt hb ..) fun _ => Writing.low_bind (lowAll_checked hb π.1 ..) fun _ => rfl),
    keyAt_key, fun pk => Subtype.ext (key_keyAt pk.2), str_injective, fun π => ?_⟩
  · with_reducible exact Writing.low_bind (Writing.low_sample _) fun _ => Writing.low_bind (Writing.low_sample _) fun _ =>
      Writing.low_map _ (lowAll_run hb _)
  · simp only [writingAll]; rw [decode_encode]; rfl
end Vrf.Symmetric.Coded
