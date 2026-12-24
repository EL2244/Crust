import Vrf.Transparency.Witness.HiddenSpec
import Vrf.Transparency.Witness.Privacy
import Vrf.Transparency.Proof.Hidden.Shares
import Vrf.Math.Tables
/-! # The runs on fixed keys and hashes -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating Toy Vrf.Math
section Fixed
variable {X Key S F Sh C Sd : Type} [Field F] [AddCommGroup Sh] {N : ℕ} (c : Cipher Key F Sh) (H : Hash X S F C Sd)
  (γ : (Fin 4 → F) × Sd) (k : Fin N → Key) (s : Fin N → S) (masks : Bool) [Inhabited C]
def fixedMid : (x : Mid X S F Sh C (Says S F Sh) Sd Empty N) → Mid.Ans X Key S F Sh C (Says S F Sh) Sd No N x
  | .inl q => fixedBack c H γ k s masks q
  | .inr (j, _, _, p, y) => (c.r (k j) (H.points p y 0), H.points p y, fun i => c.E (c.r (k j) (H.points p y 0)) (H.points p y i.succ))
theorem fixed_sealed {α} (T : Server X Key S F Sh C (Says S F Sh) Sd No N α) :
    fixed (fixedBack c H γ k s masks) (sealed c T) = fixed (fixedMid c H γ k s masks) T := by
  refine fixed_via _ _ _ (fun x => ?_) T
  rcases x with q | ⟨j, l, h, p, y⟩
  · rfl
  · exact congrArg (fun z => PMF.pure (c.r (k j) (H.points p y 0), z, _)) (Fin.cons_self_tail (H.points p y))
def Gives {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) (p : Prog Q R α) (a : α) : Prop := fixed g p = .pure a
theorem Gives.bind {Q α β : Type} {R : Q → Type} {g : (x : Q) → R x} {p : Prog Q R α} {f : α → Prog Q R β} {a b} (h : Gives g p a)
    (h' : Gives g (f a) b) : Gives g (p >>= f) b := by rw [Gives, fixed_seq, h, PMF.pure_bind]; exact h'
def Runs {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) (p : Prog Q R α) (P : α → Prop) : Prop := ∃ a, Gives g p a ∧ P a
theorem Runs.ask {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {g : (x : Q') → R' x} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {x}
    {f : R x → Prog Q R α} {t r P} (e : Gives g (h x t) r) (e' : Runs g ((f r.1).serve h r.2) P) : Runs g ((Prog.ask x f).serve h t) P :=
  e'.imp fun _ e' => ⟨e.bind e'.1, e'.2⟩
theorem Runs.ret {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {g : (x : Q') → R' x} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {a : α}
    {t} {P : _ → Prop} (e : P (a, t)) : Runs g ((Prog.ret a).serve h t) P := ⟨_, rfl, e⟩
def made (j : Fin N) (p : Pub S F) (y : F) (z : Link F) (kind : Kind) (com : C) (e : ℕ) : Item F C × Opening Key C :=
  let r := c.r (k j) (H.points (pk p) y 0)
  let a : Entry F C := ⟨c.E r (H.points (pk p) y 1), z.2.1 + c.E r (H.points (pk p) y 2), z.2.2 + c.E r (H.points (pk p) y 3), kind, com, e⟩
  (⟨y, a, H.points (pk p) y, (c.E r (H.points (pk p) y 4), z.2.1, if kind = .carried then z.2.2 else H.digest (pk p, y, a)), z⟩, ⟨r, kind, com, e⟩)
variable {c H γ k s masks} {first : ℕ} {hidden : X → Prop} {b : Bool} {t : Desk X Key S F C N} [Fintype F]
theorem gives_join {new x₀ x₁ com e} (x) (hx : (if b then x₁ else x₀) = x) (h : ¬ Refused first hidden t new x₀ x₁)
    (f : t.slots.find? (·.x = x) = none) (n : labelOf c H k s t.gen x ∉ t.items.map (·.y)) : Gives (fixedMid c H γ k s masks)
    (server c H.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) first hidden b (.put new x₀ x₁ com e) t)
    (let y := labelOf c H k s t.gen x; let r := made c H k t.gen t.pub y (y, H.name x, 0) .registered com e
     (some (y, r.1.entry), joined t x₀ x₁ x y r)) := by
  rw [server_put, if_neg h, hx, f]
  refine Gives.bind (a := H.name x) rfl (Gives.bind (a := labelOf c H k s t.gen x) rfl ?_)
  rw [if_neg n]; rfl
theorem gives_renew {new x₀ x₁ com e} (x) (hx : (if b then x₁ else x₀) = x) (h : ¬ Refused first hidden t new x₀ x₁) (a)
    (f : t.slots.find? (·.x = x) = some a) (n : a.last.1 ∉ t.items.map (·.y)) : Gives (fixedMid c H γ k s masks)
    (server c H.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) first hidden b (.put new x₀ x₁ com e) t)
    (let r := made c H k t.gen t.pub a.last.1 a.last .update com e; (some (a.last.1, r.1.entry), updated t x a r)) := by
  rw [server_put, if_neg h, hx, f, Option.elim, renew, if_neg n]; rfl
theorem gives_audit {ys} (h : ¬ t.dead) : Gives (fixedMid c H γ k s masks)
    (server c H.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) first hidden b (.audit ys) t)
    (some (t.pub, some (.anchors t.pub ((ys.filterMap fun y => t.items.find? fun a => a.y = y ∧ a.entry.kind ≠ .update).map (·.anchorRow)))), t) := by
  rw [server, if_neg h]; rfl
theorem gives_lookup {x} (h : ¬ (t.dead ∨ first ≤ t.gen ∧ hidden x)) (o) (f : t.slots.find? (·.x = x) = o) : Gives (fixedMid c H γ k s masks)
    (server c H.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) first hidden b (.lookup x) t)
    (some (o.elim (.absent (labelOf c H k s t.gen x)) fun a => .present a.y a.d a.chain a.past,
      some (.direct t.pub [(H.name x, labelOf c H k s t.gen x)])), t) := by
  rw [server, if_neg h, f]; rfl
theorem no_lookup {x} (h : t.dead ∨ first ≤ t.gen ∧ hidden x) : Gives (fixedMid c H γ k s masks)
    (server c H.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) first hidden b (.lookup x) t) (none, t) := by rw [server, if_pos h]; rfl
theorem gives_steal {j} (h : j ≤ t.gen ∧ j.val < first) : Gives (fixedMid c H γ k s masks)
    (server c H.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) first hidden b (.steal j) t) (some (k j), t) := by rw [server, if_pos h]; rfl
theorem no_steal {j} (h : ¬ (j ≤ t.gen ∧ j.val < first)) : Gives (fixedMid c H γ k s masks)
    (server c H.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) first hidden b (.steal j) t) (none, t) := by rw [server, if_neg h]; rfl
theorem gives_pass {q} : Gives (fixedMid c H γ k s masks)
    (server c H.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) first hidden b (.pass q) t) (fixedBack c H γ k s masks (.pass q), t) := rfl
def turnOf (c : Cipher Key F Sh) (H : Hash X S F C Sd) (γ : (Fin 4 → F) × Sd) (k : Fin N → Key) (s : Fin N → S) (masks : Bool)
    (t : Desk X Key S F C N) (j : Fin N) (e : ℕ) : Option (Turn S F Sh C (Says S F Sh)) × Desk X Key S F C N :=
  let p := H.pub (pkOf c H k s j)
  let r := (t.slots.zip (t.slots.map fun a => labelOf c H k s j a.x)).map fun a => (a.1, made c H k j p a.2 a.1.last .carried default e)
  let m (i : Fin (t.items.length + r.length)) := (H.pad γ.2 i, if masks then c.E (k j) (H.pad γ.2 i) else 0)
  let l := t.items.zipIdx.map (carryRow c H.digest t.pub γ.1 m true)
  let l' := ((r.map (·.2.1)).zipIdx t.items.length).map (carryRow c H.digest p γ.1 m false)
  (some (p, (r.map (·.2.1)).map (fun a => (a.y, a.entry, a.takes.1)), (some (.direct t.pub []), some (.direct p [])), (l ++ l').map (·.share),
    [some (.carry t.pub p γ.1 l), some (.carry p p γ.1 l'), some (.anchors p ((r.map (·.2.1)).map (·.anchorRow)))]),
  ⟨j, p, r.map (·.2.1), r.map fun s => ⟨s.1.x, s.2.1.y, s.1.last.2.2, [s.2.2], s.1.all, s.1.all, s.2.1.gives⟩, t.names, t.dead⟩)
theorem gives_rotate {e} (h : ¬ t.dead ∧ t.gen.val + 1 < N) (n : ¬ Clash t (t.slots.map fun a => labelOf c H k s ⟨_, h.2⟩ a.x)) :
    Gives (fixedMid c H γ k s masks) (server c H.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) first hidden b (.rotate e) t)
    (turnOf c H γ k s masks t ⟨_, h.2⟩ e) := by
  have so (l : List (Item F C)) : sorted (fun _ _ => true) l = l := List.mergeSort_of_pairwise (List.pairwise_of_forall fun _ _ => rfl)
  rw [server_rotate, dif_pos h]
  generalize (⟨_, h.2⟩ : Fin N) = j at *
  refine Gives.bind rfl (Gives.bind (a := H.pub (pkOf c H k s j)) rfl (Gives.bind (fixed_mapM _ _ (fun a => labelOf c H k s j a.x) _ fun _ _ => rfl) ?_))
  rw [if_neg n]
  refine Gives.bind (fixed_mapM _ _ (fun a => (a.1, made c H k j _ a.2 a.1.last .carried default e)) _ fun _ _ => rfl) ?_
  rw [carry_eq, turned, show List.mergeSort _ _ = _ from so _, so, so]
  exact Gives.bind (Gives.bind rfl (Gives.bind (a := γ) rfl (Gives.bind (fixed_each_pure _ _ _ fun _ => rfl) rfl))) rfl
theorem chance_eq [NeZero N] {first hidden A} (v : Prop) [Decidable v] (h : Runs (fixedMid c H γ k s masks)
    (A.serve (fun q => server c H.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) (first q) (hidden q) b q)
      ⟨0, H.pub (pkOf c H k s 0), [], [], fun _ => [], false⟩) (·.1 ↔ v)) : chance c H γ k s masks first hidden b A = if v then 1 else 0 := by
  obtain ⟨r, h, e⟩ := h
  rw [chance, fixed_pr, fixed_sealed]
  have : Gives (fixedMid c H γ k s masks) (back' (.pub 0 false) >>= fun p : Pub S F => Prod.fst <$> A.serve
    (fun q => server c H.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) (first q) (hidden q) b q) ⟨0, p, [], [], fun _ => [], false⟩) r.1 :=
    .bind (a := H.pub (pkOf c H k s 0)) rfl (.bind h rfl)
  rw [this]
  split <;> simp [PMF.pure_apply, *]
end Fixed
theorem served : Served := by
  intro X Key S F Sh C Sd _ _ _ _ c H γ k s x x' v v' first b y z set h₁ h₂ h₃ h₄
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false] at h₁
  refine (chance_eq True ?_).trans (if_pos trivial)
  refine .ask (gives_join x (ite_self _) (by simp [Refused]) rfl (by simp)) ?_
  refine .ask (gives_renew x (ite_self _) (by simp [Refused, joined]) _ (by simp [joined]; rfl) (by
    simp [joined, made]; exact Ne.symm h₁.1.1)) ?_
  refine .ask (gives_audit (by simp [updated, joined])) ?_
  refine .ask (gives_lookup (by simp [updated, joined]) _ (by simp [updated, joined, Slot.next]; rfl)) ?_
  refine .ask (gives_rotate ⟨by simp [updated, joined], Nat.one_lt_two⟩ (by
    simp [Clash, updated, joined, made, Slot.next]; exact ⟨Ne.symm h₁.1.2, Ne.symm h₁.2.1⟩)) ?_
  refine .ask (gives_lookup (by simp [turnOf, updated, joined]) _ (by simp [turnOf, updated, joined, Slot.next]; rfl)) ?_
  refine .ask (gives_lookup (by simp [turnOf, updated, joined]) none (by simp [turnOf, updated, joined, Slot.next, h₃])) ?_
  refine .ret (iff_true_intro ?_)
  simp only [turnOf, updated, joined, Slot.next, List.nil_append, List.map_cons, List.map_nil, if_true, List.cons_append,
    List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons, List.zipIdx_nil, List.length_cons, List.length_nil, Option.elim]
  have e1 h : (⟨(0 : Fin 2).val + 1, h⟩ : Fin 2) = 1 := rfl
  have pp j : pk (H.pub (pkOf c H k s j)) = pkOf c H k s j := rfl
  simp only [e1, pp]
  obtain ⟨⟨n₁, n₂⟩, n₃, -⟩ := h₁
  simp only [y, z, pointer] at n₁ n₂ n₃ h₂ h₄
  refine ⟨⟨?_, ⟨rfl, ?_, ?_, ?_, ?_⟩, Fin.forall_fin_one.2 ⟨Nat.two_pos, ⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals simp [made, pp, Gen.carried, Gen.anchors, Gen.at, Hash.anchorRow, Item.anchorRow, Hash.carryRow, carryRow, Answer.history,
    Answer.rebuilt, follow, rebuild, Back, Finset.sum_range_succ, Ne.symm n₁, Ne.symm n₂, Ne.symm n₃, Ne.symm h₂, Ne.symm h₄, n₁, n₂, n₃]
  have cyc (a b d e f : Sh) : a + (d + e) + (b + a + (e + f)) + (b + (f + d)) = 0 := by
    rw [show a + (d + e) + (b + a + (e + f)) + (b + (f + d)) = (a + a) + (b + b) + (d + d) + (e + e) + (f + f) by abel]; simp [set.2]
  exact cyc ..
namespace Small
theorem apart : Apart := by unfold Apart; decide +kernel
theorem broken : Broken := by
  have join {first hidden b} {t : Desk F8 F8 Bool F8 F8 2} {new x₀ x₁ com e} (m x) := gives_join (c := c) (H := H₀) (γ := (γ₀, ())) (k := ![1, 3])
    (s := ![false, true]) (masks := m) (first := first) (hidden := hidden) (b := b) (t := t) (new := new) (x₀ := x₀) (x₁ := x₁) (com := com) (e := e) x
  have rot (m b : Bool) : play m (fun _ => 0) (fun _ _ => True) b cancel = if m = false ∧ b = true then 1 else 0 := by
    unfold play; refine chance_eq _ ?_
    refine .ask (join m 1 (ite_self _) (by simp [Refused]) rfl (by simp)) ?_
    refine .ask (join m 2 (ite_self _) (by simp [Refused, joined]; decide) (by simp [joined]; decide) (by simp [joined]; decide +kernel)) ?_
    cases b
    · refine .ask (gives_renew 1 rfl (by simp [Refused, joined]) _ (by simp [joined]; rfl) (by simp [joined]; decide +kernel)) ?_
      refine .ask (gives_rotate ⟨by simp [updated, joined], Nat.one_lt_two⟩ (by
        simp [Clash, updated, joined, Slot.next, show (2 : F8) ≠ 1 by decide]; decide +kernel)) ?_
      refine .ret ?_
      simp only [updated, joined, List.nil_append, List.cons_append, List.map_cons, List.map_nil, if_true, show (2 : F8) ≠ 1 by decide,
        if_false]
      cases m <;> decide +kernel
    · refine .ask (gives_renew 2 rfl (by simp [Refused, joined]) _ (by simp [joined, show (1 : F8) ≠ 2 by decide]; rfl)
        (by simp [joined]; decide +kernel)) ?_
      refine .ask (gives_rotate ⟨by simp [updated, joined], Nat.one_lt_two⟩ (by
        simp [Clash, updated, joined, Slot.next, show (1 : F8) ≠ 2 by decide]; decide +kernel)) ?_
      refine .ret ?_
      simp only [updated, joined, List.nil_append, List.cons_append, List.map_cons, List.map_nil, if_true, show (1 : F8) ≠ 2 by decide,
        if_false]
      cases m <;> decide +kernel
  have lk (b : Bool) : play true (fun _ => 0) (fun q _ => ¬ q matches .lookup _) b look = if b = true then 1 else 0 := by
    unfold play; refine chance_eq _ ?_
    refine .ask (join _ _ rfl (by simp [Refused]) rfl (by simp)) ?_
    cases b
    · refine .ask (gives_lookup (by simp [joined]) none (by simp [joined]; decide)) ?_; exact .ret (by simp)
    · refine .ask (gives_lookup (by simp [joined]) _ (by simp [joined]; rfl)) ?_; exact .ret (by simp)
  have st (b : Bool) : play true (fun q => if q matches .steal _ then 1 else 0) (fun _ _ => True) b steal = if b = true then 1 else 0 := by
    unfold play; refine chance_eq _ ?_
    refine .ask (join _ _ rfl (by simp [Refused]) rfl (by simp)) ?_
    refine .ask (gives_audit (by simp [joined])) ?_
    refine .ask (gives_steal (by simp [joined])) ?_
    refine .ask gives_pass (.ret ?_)
    cases b <;> decide +kernel
  refine ⟨⟨fun b => ?_, (lk true).trans (if_pos rfl), (lk false).trans (if_neg nofun)⟩,
    ⟨fun b => ?_, (st true).trans (if_pos rfl), (st false).trans (if_neg nofun)⟩, fun b => by simp [rot], by simp [Wins, rot]⟩
  · unfold play; refine (chance_eq False ?_).trans (if_neg id)
    refine .ask (join _ _ rfl (by simp [Refused]) rfl (by simp)) ?_
    refine .ask (no_lookup (by simp)) ?_; exact .ret Iff.rfl
  · unfold play; refine (chance_eq False ?_).trans (if_neg id)
    refine .ask (join _ _ rfl (by simp [Refused]) rfl (by simp)) ?_
    refine .ask (gives_audit (by simp [joined])) ?_
    refine .ask (no_steal (by simp)) ?_; exact .ret Iff.rfl
theorem budget : Budget := fun a q => by
  simp [Attacker.Fits, Law.Calls, call, Prog.bind_eq, Prog.bind]; omega
theorem premises : Premises := by
  refine ⟨setting, PMF.map_id _, id, ⟨fun _ => rfl, fun _ => rfl, fun _ _ => trivial, fun _ _ => le_rfl, fun _ _ => trivial,
    fun _ _ => trivial, fun _ _ => trivial⟩, mute_hides _ _ _, fun _ => rfl, fun b => ⟨?_, ?_⟩, fun b => ?_, fun b => ?_, ?_, ?_⟩
  iterate 4 simp [run, look, sealed, sealAt, points, firstPoint, server, place, hashOf, back', Law.Calls, call, Prog.bind_eq, Prog.map_eq,
    Prog.bind, Prog.serve, Prog.via]
  · exact ⟨H₀.pub p₀⟩
  all_goals refine ⟨by simp, fun _ => ⟨by simp, fun r => ?_⟩⟩; cases r <;> trivial
theorem inhabited : Nonempty (Attacker F8 F8 Bool F8 F8 F8 Bool Unit No 2) ∧ Nonempty (Cipher F8 F8 F8) ∧
    Nonempty (System (c.rel (S := Bool)) No Bool (F8 × F8)) ∧ Nonempty (Server F8 F8 Bool F8 F8 F8 Bool Unit No 2 Prop) :=
  ⟨⟨look⟩, ⟨c⟩, ⟨mute _ _⟩, ⟨pure True⟩⟩
end Small
end Vrf.Transparency.Anchored
