import Mathlib
import NoAdvice.Method.Private
import NoAdvice.Shifts.AnyRoute
import NoAdvice.Shifts.Forest
import NoAdvice.Shifts.Rules
import NoAdvice.Shifts.SharingNotions

/-! # Which keys a part reads

Every part owns some keys. If these are drawn again, no later part changes, except through the selected products of a
sharing. Nothing in this file is about running times. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical
open Whole Shift.Maps
fold_notions

reuse Pke.IndependentFactors.Shift.Whole in ThreeXors.IndependentFactors.Shifts.Hybrids.HidingEntriesAndSharings :
  shr shr_injective shr_mem
reuse Pke.IndependentFactors.Shift.Maps.Keys in ThreeXors.IndependentFactors.Shifts.Hybrids.HidingEntriesAndSharings :
  factors_congr agree_replace block_eq
reuse Pke.IndependentFactors.Shift.Maps.Keys in ThreeXors.IndependentFactors.Shifts.Hybrids.MessagesOfEntries :
  ev_fst_mem

/-- The order in which the parts are replaced. -/
def partRank (S : Whole) (c : S.Vec) : S.Part → ℕ :=
  Sum.elim (·.rank c) (Sum.elim (fun x => S.start 0 x.1.1.1.1.pass + 2) fun _ => (S.R + 1) * S.passWidth)

variable {S : Whole} (ρ : Routes) {μ : Shift.Maps S 0 1} (k : μ.Keys) (f : S.Fixed)

/-- The parts, if x is used for the selected products of the sharings. -/
def partWith (x : S.Shares) : S.Part → S.Tb :=
  Sum.elim (Routed.Maps.Keys.entry ρ k f x) (Sum.elim (fun y => k.shared y.1 y.2) (Routed.Maps.Keys.onLanes ρ k f))

/-- The bundle to which a part belongs: an entry, a sharing, or the noise factors as a whole. -/
abbrev owner : S.Part → S.Entry ⊕ S.In × S.Ty ⊕ Unit := Sum.map id (Sum.map Prod.fst fun _ => ())

/-- A part does not read the keys of another bundle of at most its own rank. -/
theorem partWith_replace (i j : S.Part) (ne : owner j ≠ owner i) (le : partRank S f.c i ≤ partRank S f.c j) (c x) :
    partWith ρ (replace k (ownOf (owner i)) c) f x j = partWith ρ k f x j := by
  have rank : ∀ o ∈ ownOf (owner i), S.rank f.c o = partRank S f.c i := by
    rcases i with y | y | _
    exacts [rank_ownEntry f.c y, rank_ownShare f.c y.1, rank_ownLanes f.c]
  have same (o) (h : o ∈ ownOf (owner j) ∨ partRank S f.c j < S.rank f.c o) : replace k (ownOf (owner i)) c o = k o :=
    replace_of_notMem k c fun mem => h.elim (fun mem' => Set.disjoint_left.1 (disjoint_ownOf ne) mem' mem)
      fun lt => by have := rank o mem; omega
  rcases j with y | y | l
  exacts [Routed.Maps.Keys.entry_dep ρ x y same, congrFun (congrArg Prod.fst (Keys.share_dep (f := f) y.1 same)) y.2,
    congrFun (Routed.Maps.Keys.lanes_dep ρ same) l]

/-- The selected products are blind to their windows. -/
theorem products_fit : S.Fit (k.products f) := fun u ty y j => by
  simp only [Keys.products, onSide]
  split_ifs
  exacts [⟨ev_fst_mem u ty (y, j), (μ.maps u ty).snd_mem ..⟩, ⟨zero_mem _, zero_mem _⟩]

/-- With its own keys drawn again, an entry is a sum of independent roots and a constant. -/
theorem law_entry (x : S.Shares) (y : S.Entry) :
    (law fun c => Routed.Maps.Keys.entry ρ (replace k (S.ownEntry y) c) f x y) =
      law fun b : ∀ i, S.F.Key S.depth (y.root i) =>
        ∑ i, rootValue S.toEngine (y.root i) (b i) + Routed.Maps.Keys.msg ρ k f x y := by
  have inj : y.root.Injective := Entry.root_injective.comp (sigma_mk_injective (i := y))
  simp only [Routed.Maps.Keys.entry, value_root,
    Routed.Maps.Keys.msg_congr ρ x y (agree_replace k (rank_ownEntry f.c y) _)]
  exact law_comp (law_replace k (A := S.ownEntry y) (ι := fun i => .inl (y.root i)) (Sum.inl_injective.comp inj)
    fun i => ⟨i, rfl⟩) fun b => ∑ i, rootValue S.toEngine (y.root i) (b i) + Routed.Maps.Keys.msg ρ k f x y

/-! ## The keys of a sharing -/
variable (x : S.In × S.Ty)

/-- The root that stands for a symbol of a sharing. -/
def symbolRoot (i : S.Tgs x.1.1 × S.SIdx x.1.1.1.pass) : S.Rt := shr x i

/-- The aggregates and the selected products of a sharing, for its key κ and the values v of its symbols. -/
def sharingView (κ : ∀ y, (μ.maps x.1 x.2).K y) (v : S.Tgs x.1.1 × S.SIdx x.1.1.1.pass → S.Tb) :=
  (aggregates (μ.maps x.1 x.2) (fun y => S.ev k.roots ((S.norm x.1.1).left y x.2))
      (fun y => S.ev k.roots ((S.norm x.1.1).right y x.2)) κ fun y ν => v (y, ν),
    selected (μ.maps x.1 x.2) (fun y => S.side f.c y.1.2) κ fun y ν => v (y, ν))

theorem sharing_eq : (k.shared x, k.products f x) = sharingView k f x (k (.inr (.inl x)))
    fun i => rootValue S.toEngine (symbolRoot x i) (k (.inl (symbolRoot x i))) := block_eq k x

/-- The selected products of a sharing depend only on its own keys. -/
theorem products_replace (b : S.Entry ⊕ S.In × S.Ty ⊕ Unit) (ne : .inr (.inl x) ≠ b) (c) :
    Keys.products (replace k (ownOf b) c) f x = k.products f x := by
  have same (o) (mem : o ∈ S.ownShare x) : replace k (ownOf b) c o = k o :=
    replace_of_notMem k c (Set.disjoint_left.1 (disjoint_ownOf ne) mem)
  refine (congrArg Prod.snd (sharing_eq ..)).trans (Eq.trans ?_ (congrArg Prod.snd (sharing_eq k f x)).symm)
  simp only [sharingView, same _ (.inl rfl), fun i => same (.inl (symbolRoot x i)) (shr_mem x i)]

/-- With its own keys drawn again, a sharing is run afresh on the same factors. -/
theorem law_sharing :
    (law fun c => (Keys.shared (replace k (S.ownShare x) c) x, Keys.products (replace k (S.ownShare x) c) f x)) =
      law fun p : (∀ y, (μ.maps x.1 x.2).K y) × ∀ i, S.F.Key S.depth (symbolRoot x i) =>
        sharingView k f x p.1 fun i => rootValue S.toEngine (symbolRoot x i) (p.2 i) := by
  let ι : Option _ → S.Holder := fun o => o.elim (.inr (.inl x)) fun i => .inl (symbolRoot x i)
  have inj : ι.Injective := by
    rintro (_ | i) (_ | i') eq
    exacts [rfl, (nomatch eq), (nomatch eq), congrArg some (shr_injective x (Sum.inl.inj eq))]
  have own : ∀ o, ι o ∈ S.ownShare x := fun | none => .inl rfl | some i => shr_mem x i
  have fresh := (law_comp (law_replace k inj own) Equiv.piOptionEquivProd).trans
    (law_bijective (Equiv.piOptionEquivProd (β := fun o => μ.HKey (ι o))).bijective)
  refine law_eq_of_unif (fun c => (replace k (S.ownShare x) c (.inr (.inl x)),
    fun i => replace k (S.ownShare x) c (.inl (symbolRoot x i)))) fresh fun c => ?_
  obtain ⟨left, right⟩ := factors_congr x (agree_replace k (rank_ownShare f.c x) c)
  have same : sharingView (replace k (S.ownShare x) c) f x = sharingView k f x := funext₂ fun κ v =>
    Prod.ext (congrArg₂ (aggregates (μ.maps x.1 x.2) · · κ fun y ν => v (y, ν)) left right) rfl
  rw [sharing_eq, same]

/-! ## The later parts -/

/-- The parts of the revealed tables. -/
def parts : S.Part → S.Tb := partWith ρ k f (k.products f)

theorem parts_replace {i : S.Part} (notShared : ∀ x, .inr (.inl x) ≠ owner i) (c) :
    parts ρ (replace k (ownOf (owner i)) c) f = partWith ρ (replace k (ownOf (owner i)) c) f (k.products f) :=
  congrArg (partWith ρ _ f) (funext fun x => products_replace k f x _ (notShared x) c)

theorem parts_after_entry (y : S.Entry) (c) (i : S.Part) (other : .inl y ≠ i)
    (le : partRank S f.c (.inl y) ≤ partRank S f.c i) : parts ρ (replace k (S.ownEntry y) c) f i = parts ρ k f i :=
  (congrFun (parts_replace ρ k f (i := .inl y) nofun c) i).trans
    (partWith_replace ρ k f (.inl y) i (by rcases i with _ | _ <;> simp_all [eq_comm]) le c _)

theorem parts_after_lanes (l c) (i : S.Part) (other : ∀ l, .inr (.inr l) ≠ i)
    (le : partRank S f.c (.inr (.inr l)) ≤ partRank S f.c i) :
    parts ρ (replace k S.ownLanes c) f i = parts ρ k f i := by
  refine (congrFun (parts_replace ρ k f (i := .inr (.inr l)) nofun c) i).trans
    (partWith_replace ρ k f (.inr (.inr l)) i ?_ le c _)
  rcases i with _ | _ | l'
  exacts [nofun, nofun, (other l' rfl).elim]

theorem parts_after_sharing (l c) (i : S.Part) (other : ∀ l, .inr (.inl (x, l)) ≠ i)
    (le : partRank S f.c (.inr (.inl (x, l))) ≤ partRank S f.c i) : parts ρ (replace k (S.ownShare x) c) f i =
      partWith ρ k f (Function.update (k.products f) x (Keys.products (replace k (S.ownShare x) c) f x)) i := by
  have products : Keys.products (replace k (S.ownShare x) c) f =
      Function.update (k.products f) x (Keys.products (replace k (S.ownShare x) c) f x) := funext fun x' => by
    by_cases same : x' = x
    · subst same
      rw [Function.update_self]
    · rw [Function.update_of_ne same]
      exact products_replace k f x' (.inr (.inl x)) (by simpa using same) c
  rw [← products]
  refine partWith_replace ρ k f (.inr (.inl (x, l))) i ?_ le c _
  rcases i with _ | ⟨x', l'⟩ | _
  exacts [nofun, fun eq => other l' (by simpa using eq.symm), nofun]

end NoAdvice.Shifts
