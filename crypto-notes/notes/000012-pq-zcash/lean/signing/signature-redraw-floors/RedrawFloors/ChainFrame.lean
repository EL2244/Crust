import RedrawFloors.ChainEval
import RedrawFloors.HashGraphSound
/-! The cells of the chain tree form a graph of honest values. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Chain
open Tree (Node pre)

inductive HP (L h w c : ℕ) (K K' M : Type)
  | n (p : Pos L h w c K K')
  | salt (m : M)
  | ix (m : M)
  | dig (m : M)

variable {L h w c : ℕ} {K K' V Y M S K2 B2 : Type}
instance [Fintype K] [Fintype K'] [Fintype M] : Fintype (HP L h w c K K' M) := derive_fintype% _

def HV (rV : Y → V) (a : HP L h w c K K' M → Y) : Pos L h w c K K' → V := fun p => rV (a (.n p))
def cell (rV : Y → V) (rI : Y → Idx L h) (z : Y) (a : HP L h w c K K' M → Y) :
    HP L h w c K K' M → Cell L h w c K K' V M
  | .n p => .node p (inp (rV z) (HV rV a) p)
  | .salt m => .salt (rV z) m
  | .ix m => .ix (rV z) m
  | .dig m => .dig (rV (a (.salt m))) (rI (a (.ix m))) m
def pos : Cell L h w c K K' V M → HP L h w c K K' M
  | .node p _ => .n p
  | .salt _ m => .salt m
  | .ix _ m => .ix m
  | .dig _ _ m => .dig m
def hrank : HP L h w c K K' M → ℕ
  | .n p => rank p
  | .dig _ => 1
  | _ => 0
def kid : HP L h w c K K' M → Option (HP L h w c K K' M)
  | .n (.ch u s g i) => Fin.cases none (fun i => some (.n (.ch u s g i.castSucc))) i
  | .n (.fs _ _ _) => none
  | .n (.fm idx g i n) => Fin.lastCases (some (.n (.fs idx g n))) (fun _ => some (.n (.fr idx))) i
  | .n p => some (.n p)
  | .dig m => some (.salt m)
  | _ => none
def kv [Inhabited V] : Cell L h w c K K' V M → V
  | .node _ (.one x) => x
  | .node _ _ => default
  | .salt z _ => z
  | .ix z _ => z
  | .dig R _ _ => R
def dg : Cell L h w c K K' V M → Option (Idx L h × M)
  | .dig _ i m => some (i, m)
  | _ => none
/-- values that the forger is given from the start -/
def pub : Pos L h w c K K' → Prop
  | .ch _ _ _ i => i = Fin.last w
  | .fs _ _ _ => False
  | _ => True
def Kn (Op : (HP L h w c K K' M → Y) → List M → Pos L h w c K K' → Prop) (a : HP L h w c K K' M → Y)
    (ms : List M) : HP L h w c K K' M → Prop
  | .n p => pub p ∨ Op a ms p
  | .salt m => m ∈ ms
  | .ix m => m ∈ ms
  | .dig m => m ∈ ms
structure OpOk (Op : (HP L h w c K K' M → Y) → List M → Pos L h w c K K' → Prop) : Prop where
  sm : ∀ a b ms, (∀ p, pub p → b (.n p) = a (.n p)) →
    (∀ m ∈ ms, b (.ix m) = a (.ix m) ∧ b (.dig m) = a (.dig m)) → ∀ p, Op b ms p ↔ Op a ms p
  mono : ∀ a ms m p, Op a ms p → Op a (m :: ms) p
  up : ∀ a ms u s g (i : Fin w), Op a ms (.ch u s g i.castSucc) → Op a ms (.ch u s g i.succ)
/-- the cell x and its answer in f are harmless -/
def Ok (rV : Y → V) (rI : Y → Idx L h) (Op : (HP L h w c K K' M → Y) → List M → Pos L h w c K K' → Prop)
    (z : Y) (a : HP L h w c K K' M → Y) (ms : List M)
    (f : Cell L h w c K K' V M → Y) (x : Cell L h w c K K' V M) : Prop :=
  (x = cell rV rI z a (pos x) → ∃ q, kid (pos x) = some q ∧ Kn Op a ms q) ∧
    (dg x = none → rV (f x) = rV (a (pos x)) → x = cell rV rI z a (pos x))

variable {rV : Y → V} {rI : Y → Idx L h} {Op : (HP L h w c K K' M → Y) → List M → Pos L h w c K K' → Prop}

lemma opn_ok (o : OpOk Op) (a ms p q) (h1 : kid p = some q) (h2 : Kn Op a ms q) : Kn Op a ms p ∧
    ∀ z z' b, (∀ p, Kn Op a ms p → b p = a p) → cell rV rI z' b p = cell rV rI z a p := by
  cases p with
  | salt => simp [kid] at h1
  | ix => simp [kid] at h1
  | dig m =>
    obtain rfl := Option.some.inj h1
    exact ⟨h2, fun z z' b hb => by simp only [cell, hb (.salt m) h2, hb (.ix m) h2]⟩
  | n p =>
    suffices H : Kn Op a ms (.n p) ∧ ¬ Sec p ∧ ∀ q ∈ kids p, Kn Op a ms (.n q) from
      ⟨H.1, fun z z' b hb => congrArg _ ((inp_iff ..).2
        ⟨fun s => absurd s H.2.1, fun q hq => congrArg rV (hb _ (H.2.2 q hq))⟩)⟩
    cases p with
    | ch u s g i =>
      induction i using Fin.cases with
      | zero => simp [kid] at h1
      | succ i =>
        simp only [kid, Fin.cases_succ, Option.some.injEq] at h1
        subst h1
        refine ⟨Or.inr (o.up _ _ _ _ _ _ (h2.resolve_left (Fin.castSucc_lt_last i).ne)), by simp [Sec], ?_⟩
        simp only [kids, Fin.cases_succ]; rintro q rfl; exact h2
    | mt u i n =>
      refine ⟨Or.inl trivial, id, fun q hq => Or.inl ?_⟩
      induction i using Fin.lastCases <;> simp only [kids, Fin.lastCases_last, Fin.lastCases_castSucc] at hq <;>
        obtain ⟨_, rfl⟩ := hq <;> simp [pub]
    | fs => simp [kid] at h1
    | fm idx g i n =>
      refine ⟨Or.inl trivial, id, fun q hq => ?_⟩
      induction i using Fin.lastCases <;>
        simp only [kids, kid, Fin.lastCases_last, Fin.lastCases_castSucc, Option.some.injEq] at hq h1
      · obtain rfl := hq; exact h1 ▸ h2
      · obtain ⟨_, rfl⟩ := hq; exact Or.inl trivial
    | fr => exact ⟨Or.inl trivial, id, by rintro q ⟨_, rfl⟩; exact Or.inl trivial⟩

lemma kv_ok [Inhabited V] (z a ms p) (H : ¬ ∃ q, kid p = some q ∧ Kn Op a ms q) :
    kv (cell rV rI z a p) = rV ((kid p).elim z a) := by
  cases p with
  | n p =>
    cases p with
    | ch u s g i => induction i using Fin.cases <;> simp [kv, cell, inp, kid, HV]
    | mt => exact absurd ⟨_, rfl, Or.inl trivial⟩ H
    | fs => rfl
    | fm idx g i n =>
      induction i using Fin.lastCases with
      | last => simp [kv, cell, inp, kid, HV]
      | cast i => exact absurd ⟨.n (.fr idx), by simp [kid], Or.inl trivial⟩ H
    | fr => exact absurd ⟨_, rfl, Or.inl trivial⟩ H
  | _ => rfl

variable [Fintype K] [Fintype K'] [Inhabited V]

/-- Building a closed set of positions gives the honest values and reads the honest cells. -/
lemma ev_hon {α : Type} {z a} {f : Cell L h w c K K' V M → Y} (hf : ∀ p, f (cell rV rI z a p) = a p)
    {T : Finset (Pos L h w c K K')} (cl : ∀ p ∈ T, ∀ q ∈ kids p, q ∈ T) :
    ∃ val, (∀ p ∈ T, val p = HV rV a p) ∧ ∀ k : _ → Q (Cell L h w c K K' V M) Y α,
      (ev rV (rV z) T default k).run f = (k val).run f ∧ ∀ x, x ∈ (ev rV (rV z) T default k).calls f ↔
        (∃ p ∈ T, x = cell rV rI z a (.n p)) ∨ x ∈ (k val).calls f := by
  obtain ⟨val, s, t⟩ := ev_spec (α := α) rV (rV z) f T default
  have u := s.up (z0 := rV z) (H := HV rV a) (fun p => congrArg rV (hf (.n p)))
    fun p hp => ⟨fun _ => rfl, fun q hq hn => absurd (cl p hp q hq) hn⟩
  refine ⟨val, fun p hp => (u p hp).1, fun k => ⟨(t k).1, fun x => ?_⟩⟩
  rw [(t k).2]
  exact or_congr_left (exists_congr fun p => and_congr_right fun hp => by rw [(u p hp).2]; rfl)

omit [Fintype K] [Fintype K'] [Inhabited V] in
lemma hon_iff {z a} {T : Finset (Pos L h w c K K')} {x : Cell L h w c K K' V M} :
    (∃ p ∈ T, x = cell rV rI z a (.n p)) ↔ x = cell rV rI z a (pos x) ∧ ∃ p ∈ T, pos x = .n p :=
  ⟨fun ⟨p, h1, h2⟩ => by subst h2; exact ⟨rfl, p, h1, rfl⟩, fun ⟨h1, p, h2, h3⟩ => ⟨p, h2, h3 ▸ h1⟩⟩

lemma top_mem (u : Node L (Word h)) : (.mt u 0 fun _ => false : Pos L h w c K K') ∈ tree u :=
  mem_tree.2 (Or.inr ⟨0, fun _ => false, congrArg _ (cut_zero _).symm⟩)

variable [Fintype Y] [Nonempty Y]

def frame (sc : Scheme (Cell L h w c K K' V M) Y M Y Unit V V S) (rD : Y → K2 → B2) (once : Prop)
    (SG : Idx L h → M → HP L h w c K K' M → Prop) (sigH : (HP L h w c K K' M → Y) → M → S) (o : OpOk Op)
    (mu : ∀ x, sc.μ x = Law.unif Y) (coin0 : sc.coin0 = Law.unif Y) (hg : sc.Gen = gen rV)
    (hs : ∀ z a f m r, (∀ p, f (cell rV rI z a p) = a p) → (sc.Sign (rV z) m r).run f = sigH a m ∧
      ∀ x, x ∈ (sc.Sign (rV z) m r).calls f ↔ x = cell rV rI z a (pos x) ∧ SG (rI (a (.ix m))) m (pos x))
    (sm : ∀ a b ms m, m ∈ ms → (∀ p, Kn Op a ms p → b p = a p) → sigH b m = sigH a m)
    (fg : ∀ z a ms m s f, m ∉ ms →
      (once → ∀ m1 ∈ ms, ∀ m2 ∈ ms, rI (a (.ix m1)) = rI (a (.ix m2)) → m1 = m2) →
      (sc.Ver (HV rV a (.mt (fun _ => none) 0 fun _ => false)) m s).run f = true →
      (∀ x ∈ (sc.Ver (HV rV a (.mt (fun _ => none) 0 fun _ => false)) m s).calls f, Ok rV rI Op z a ms f x) →
      ∃ x ∈ (sc.Ver (HV rV a (.mt (fun _ => none) 0 fun _ => false)) m s).calls f, ∃ i, dg x = some (i, m) ∧
        ∀ g, ∃ m' ∈ ms, rI (a (.ix m')) = i ∧ rD (a (.dig m')) g = rD (f x) g) :
    Graph.Frame (HP L h w c K K' M) (Cell L h w c K K' V M) V Y M (Idx L h) K2 B2 V V S where
  sc := sc
  rV := rV
  rI := rI
  rD := rD
  pos := pos
  cell := cell rV rI
  rank := hrank
  kid := kid
  kv := kv
  ixp := .ix
  dmp := .dig
  dg := dg
  Kn := Kn Op
  once := once
  G0 q := ∃ p ∈ tree fun _ => none, q = .n p
  SG := SG
  skH := rV
  pkH a := HV rV a (.mt (fun _ => none) 0 fun _ => false)
  sigH := sigH
  mu := mu
  coin0 := coin0
  pos_cell z a p := by cases p <;> rfl
  cell_rank z a b p H := by
    cases p with
    | n p => exact congrArg _ ((inp_iff ..).2 ⟨fun _ => rfl, fun q hq => congrArg rV (H (.n q) (kids_rank hq))⟩)
    | dig m => simp only [cell, H (.salt m) Nat.one_pos, H (.ix m) Nat.one_pos]
    | _ => rfl
  kv_cell := kv_ok
  kn_sm a b ms H p := by
    cases p with
    | n p => exact or_congr_right (o.sm a b ms (fun p hp => H _ (Or.inl hp)) (fun m hm => ⟨H _ hm, H _ hm⟩) p)
    | _ => rfl
  kn_mono a ms m p H := by
    cases p with
    | n p => exact H.imp id (o.mono _ _ _ _)
    | _ => exact List.mem_cons_of_mem _ H
  opn := opn_ok o
  ix_kn _ _ _ := Iff.rfl
  dm_kn _ _ _ := Iff.rfl
  ix_dm _ _ := by simp
  dg_some x i m H := by cases x <;> simp_all [dg, pos]
  dg_none x m H := by cases x <;> simp_all [dg, pos]
  cell_dm z a m y p := by
    have : HV rV (Function.update a (.dig m) y) = HV rV a := by funext p; simp [HV]
    cases p <;> simp [cell, this]
  gen_run z a f hf := by
    obtain ⟨val, s, t⟩ := ev_hon (α := V × V) hf fun p => tree_closed (u := fun _ => none)
    rw [hg, gen, (t _).1, Q.run, s _ (top_mem _)]
  gen_calls z a f hf x := by
    obtain ⟨val, s, t⟩ := ev_hon (α := V × V) hf fun p => tree_closed (u := fun _ => none)
    rw [hg, gen, (t _).2, hon_iff]; simp [Q.calls]
  sign_run z a f m r hf := (hs z a f m r hf).1
  sign_calls z a f m r hf := (hs z a f m r hf).2
  pk_sm a b ms H := congrArg rV (H _ (Or.inl trivial))
  sig_sm := sm
  forgery := fg

omit [Inhabited V] [Fintype Y] [Nonempty Y]
variable {z : Y} {z' : V} {a : HP L h w c K K' M → Y} {ms : List M} {f : Cell L h w c K K' V M → Y}
  {val : Pos L h w c K K' → V}

omit [Fintype K] [Fintype K'] in
lemma down_ok {T : Finset (Pos L h w c K K')} {top} (cn : ∀ p ∈ T, p = top ∨ ∃ p' ∈ T, p ∈ kids p')
    (ht : val top = HV rV a top) (fit : ∀ p ∈ T, val p = rV (f (.node p (inp z' val p))))
    (ok : ∀ p ∈ T, Ok rV rI Op z a ms f (.node p (inp z' val p))) :
    ∀ p ∈ T, ∃ q, kid (.n p) = some q ∧ Kn Op a ms q := fun p hp =>
  (ok p hp).1 (congrArg _ (down cn ht (fun p hp e => by
    have := (ok p hp).2 rfl ((fit p hp).symm.trans e)
    simpa [cell, pos] using this) p hp))

/-- Under an honest root, a slot opens only values that were opened. -/
lemma level_ok {u s e} (ht : val (.mt u 0 fun _ => false) = HV rV a (.mt u 0 fun _ => false))
    (fit : ∀ p ∈ path u s e, val p = rV (f (.node p (inp z' val p))))
    (ok : ∀ p ∈ path u s e, Ok rV rI Op z a ms f (.node p (inp z' val p))) (g) :
    e g = 0 ∨ Op a ms (.ch u s g (e g).rev) := by
  generalize hi : (e g).rev = i
  induction i using Fin.lastCases with
  | last => exact Or.inl (by simpa using congrArg Fin.rev hi)
  | cast i =>
    obtain ⟨q, h1, h2⟩ := down_ok (fun p => path_conn) ht fit ok (.ch u s g i.succ)
      (mem_path.2 (Or.inl ⟨g, _, hi ▸ Fin.castSucc_lt_succ, rfl⟩))
    simp only [kid, Fin.cases_succ, Option.some.injEq] at h1
    subst h1
    exact Or.inr (h2.resolve_left (Fin.castSucc_lt_last i).ne)

lemma bottom_ok {idx d} (ht : val (.fr idx) = HV rV a (.fr idx))
    (fit : ∀ p ∈ fpath idx d, val p = rV (f (.node p (inp z' val p))))
    (ok : ∀ p ∈ fpath idx d, Ok rV rI Op z a ms f (.node p (inp z' val p))) (g) :
    Op a ms (.fs idx g (d g)) := by
  obtain ⟨q, h1, h2⟩ := down_ok (fun p => fpath_conn) ht fit ok _ (mem_fpath.2 (Or.inl ⟨g, Fin.last c, rfl⟩))
  simp only [kid, Fin.lastCases_last, Option.some.injEq, Fin.val_last, cut_last] at h1
  subst h1
  exact h2.resolve_left id
end Chain
end PlainSigFloors
