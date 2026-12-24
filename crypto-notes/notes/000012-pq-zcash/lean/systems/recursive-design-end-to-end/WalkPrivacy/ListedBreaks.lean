import WalkPrivacy.ExtractionTables
import WalkPrivacy.StrayFormBound
import Mathlib.Tactic.DeriveCountable
/-! star_bound for the descent through tables, where a break is a break of H among the calls of the tables,
of the stamp's header and of the ledger's list. -/
open Classical
noncomputable section
namespace WalkPrivacy
open Reproofs Law MaskedHiding NodeHiding
open PrunedLedger (Params Scheme Pair Form WForm Hash Call Break Clean)
variable {U : ℕ} (P : Params) (S : Scheme ℕ) (H : Hash ℕ) {Tau Td Bk Pb Tbl Op Ev : Type}
  (c : TableRule U Tau Td Bk Pb Tbl Op Ev (Call × Call)) (hdr : Op → Call) (more : Tbl → List Call)
namespace TableRule
/-- hdr o is the call that hashes a header, and more t lists the other calls of a table. The program names only these. -/
structure Listed : Prop where
  brk : ∀ b, c.IsBreak b → Break H b
  clash : ∀ p o o', c.clash p o o' = (hdr o, hdr o')
  slot : ∀ t i e k, c.step t i e = .inl k → k.1 ∈ c.slots t
  named : ∀ t i e b, c.step t i e = .inr (.inr (.inl b)) → b.1 ∈ more t ∧ b.2 ∈ more t
def calls (l : List Tbl) : List Call := l.flatMap fun t => hdr (c.out t) :: (c.slots t).map (hdr ·.2) ++ more t
theorem down_listed (r : c.Listed H hdr more) (τ i) {b} : ∀ (l : List Tbl) k, c.down τ i l k = .inr (.inl b) →
    b.1 ∈ hdr k.1.2 :: c.calls hdr more l ∧ b.2 ∈ hdr k.1.2 :: c.calls hdr more l
  | [], _, e => nomatch e
  | t :: l, k, e => by
    have up : ∀ {x y}, x ∈ y :: c.calls hdr more l → y ∈ hdr k.1.2 :: c.calls hdr more (t :: l) →
        x ∈ hdr k.1.2 :: c.calls hdr more (t :: l) := fun m n => (List.mem_cons.1 m).elim (· ▸ n)
      fun m => .tail _ (List.mem_append_right _ m)
    rw [down] at e
    split_ifs at e
    · rcases s : c.step t i k.2 with k' | z <;> rw [s] at e
      · have n : hdr k'.1.2 ∈ hdr k.1.2 :: c.calls hdr more (t :: l) := .tail _ (List.mem_append_left _
          (List.mem_append_left _ (.tail _ (List.mem_map.2 ⟨_, r.slot _ _ _ _ s, rfl⟩))))
        exact (down_listed r τ i l k' e).imp (up · n) (up · n)
      · cases (e : z = _)
        exact (r.named _ _ _ _ s).imp (fun m => .tail _ (List.mem_append_left _ (List.mem_append_right _ m)))
          fun m => .tail _ (List.mem_append_left _ (List.mem_append_right _ m))
    · rw [r.clash] at e; cases e; exact ⟨.tail _ (.head _), .head _⟩
    · exact (down_listed r τ i l k e).imp (up · (.head _)) (up · (.head _))
end TableRule

variable {Q cap N : ℕ} {Ξ St In X Str Os D₁ D₂ Pt Rc Ob Wd Dg Seed Sd Tb Key ν : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
  (atom : ℕ → ν) (g : Test U) (s : Bool) (e : World.Coins Tau ν Ξ Wd N Q → (Fin U → ℕ × ℕ) → List (Option ℕ) → List Tbl)
/-- 𝓜 outputs a form, and this list is not clean: the header of its stamp, the calls of the tables that e gives,
and the ledger's calls on the witnesses read from them -/
def World.Unclean (k : World.Coins Tau ν Ξ Wd N Q) (sk : Fin U → Fin N) : Prop :=
  let z := w.ends P S H R atom g s k sk; let l := e k (World.keysOf S H sk) z.2
  ∃ r h m o Y, z.1 = .found r h m o Y ∧ ¬ Clean H (hdr (c.stamp k.1.1 m o Y).2 :: c.calls hdr more l ++
    (c.dec P H k.1.1 m o l Y).getLeft?.toList.flatMap (calls P (World.hostE H atom k (World.keysOf S H sk)) h r s))
namespace WalkResults
open World
theorem breaks_listed (r : c.Listed H hdr more) (k sk) (b : w.Breaks P S H R atom g s (c.ext P H e) k sk) :
    w.Unclean P S H c hdr more R atom g s e k sk := by
  simp only [Breaks, Unclean] at b ⊢
  generalize w.ends P S H R atom g s k sk = z at b ⊢
  obtain ⟨_ | _ | ⟨r', h, m, o, Y⟩, l⟩ := z <;> obtain ⟨b, f, u⟩ := b <;> try cases f
  refine ⟨_, _, _, _, _, rfl, fun C => ?_⟩
  have no : ∀ b : Call × Call, Break H b → b.1 ∈ _ → b.2 ∈ _ → False := fun b u x y =>
    u.elim (fun u => u.1 (C.1 _ x _ y u.2)) (C.2 _ x)
  simp only [finds, TableRule.ext] at f
  rcases d : c.dec P H k.1.1 m o (e k (keysOf S H sk) l) Y with W | b' | _ <;> rw [d] at f no
  · obtain ⟨b', q, rfl⟩ := Option.map_eq_some_iff.1 f
    have q := (PrunedLedger.finder_some q).2
    exact no b' u (List.mem_append_right _ (by simpa using q.1)) (List.mem_append_right _ (by simpa using q.2))
  · cases f
    rw [TableRule.dec] at d
    rcases q : (itemsOf P H Y).findSome? _ with _ | z <;> rw [q] at d <;> cases d
    obtain ⟨i, -, q⟩ := List.exists_of_findSome?_eq_some q
    have := c.down_listed H hdr more r _ i _ _ (Sum.getRight?_eq_some_iff.1 q)
    exact no b' (r.brk _ u) (List.mem_append_left _ this.1) (List.mem_append_left _ this.2)
  · cases f

variable [NeZero U] [NeZero N] [Finite ν] [Finite Tau] [Nonempty Tau] [Finite Wd] [Nonempty Wd]
omit [NeZero U] in
theorem breaks_le (r : c.Listed H hdr more) : w.chance N (w.Breaks P S H R atom g s (c.ext P H e)) ≤
    w.chance N (w.Unclean P S H c hdr more R atom g s e) :=
  E_mono _ fun _ => E_mono _ fun _ => Pr_le _ fun sk => breaks_listed P S H c hdr more w R atom g s e r _ sk
/-- the premise of privacy_joined, from tables -/
theorem priced_tables (r : c.Rw P S H w.Fn w.chk) (l : c.Listed H hdr more) {fail brk e₁ e₂ : ℝ}
    (a : w.chance N (w.Fails P S H R atom g s (c.ext P H e)) ≤ fail)
    (b : w.chance N (w.Unclean P S H c hdr more R atom g s e) ≤ brk)
    (h₁ : ∀ i, w.euf P S H R atom g s (c.ext P H e) i ≤ e₁) (h₂ : ∀ i, w.kprf P S H R atom g s (c.ext P H e) i ≤ e₂) :
    w.Priced P S H R atom g s (c.ext P H e) fail brk e₁ e₂ :=
  ⟨descent_extract P S H w c r e, a, (breaks_le P S H c hdr more w R atom g s e l).trans b, h₁, h₂⟩
variable [Finite Td] [Nonempty Td] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂] [Finite X] [Finite Str] [Finite Dg]
  [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
/-- ε* ≤ the list of tables is not as (E1) asks + δ + the listed calls are not clean + forgery -/
theorem star_tables (hP : P.Ok) (ha : Apart U atom) (hg : g ≤ wide P) (r : c.Rw P S H w.Fn w.chk) (l : c.Listed H hdr more)
    (h1 : Nat.card Td = 2 ^ 256) (h2 : Nat.card Tau = 2 ^ 512) : let x := c.ext P H e
    w.pr0 P S N H atom R True g s End.isFound ≤ w.chance N (w.Fails P S H R atom g s x) + HidingResults.δ
      + w.chance N (w.Unclean P S H c hdr more R atom g s e) + ∑ i, (w.euf P S H R atom g s x i + w.kprf P S H R atom g s x i) := by
  have a := star_bound P S H w R atom s _ hP ha hg (descent_extract P S H w c r e) h1 h2
  have b := breaks_le P S H c hdr more w R atom g s e l
  intro x; linarith
end WalkResults

deriving instance Countable for PrunedLedger.Inst
/-- the toy cycle, with headers hashed by H -/
def toyListed (hdr : List Item → Call) (Fn : Td → Tau) :
    TableRule U Tau Td Bk (Bool × ℕ) (Tt Td) (List Item) Unit (Call × Call) :=
  let c := toyTableRule (U := U) (Bk := Bk) P S H (fun o => (hdr o).val H) Fn
  { c with step := fun t i e => (c.step t i e).map id (Sum.map id (Sum.map (Prod.map hdr hdr) id))
           clash := fun _ o o' => (hdr o, hdr o'), IsBreak := Break H }
/-- both premises of star_tables on tables hold for it, under any H -/
theorem WalkResults.listed_instance (Fn : Td → Tau) (chk) : ∃ hdr, let c := toyListed (U := U) (Bk := Bk) P S H hdr Fn
    c.Rw P S H Fn chk ∧ c.Listed H hdr fun _ => [] := by
  obtain ⟨enc, he⟩ := Countable.exists_injective_nat (List Item)
  let hdr : List Item → Call := fun o => (.an, [enc o])
  have r := (WalkResults.rec_instance (U := U) (Bk := Bk) P S H (fun o => (hdr o).val H) Fn chk).1
  refine ⟨hdr, ⟨r.own, r.kids, fun τ p o o' a b => (r.bind τ p o o' a b).imp_right fun n =>
    .inl ⟨fun q => n.1 (he (show enc o = enc o' by simpa [hdr, toyListed] using q)), n.2⟩, fun τ p t i e a b => ?_, r.check⟩,
    fun _ => id, fun _ _ _ => rfl, ?_, ?_⟩
  · have := r.app τ p t i e a b
    cases t <;> exact this
  · rintro (_ | _ | _) i e k ⟨⟩
    simp only [toyListed, toyTableRule, id]; split <;> simp
  · rintro (_ | _ | _) i e b ⟨⟩
end WalkPrivacy
