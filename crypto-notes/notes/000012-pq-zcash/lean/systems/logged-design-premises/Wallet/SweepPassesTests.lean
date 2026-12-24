import Ledger.Restore
import Premises.Lost
/-! The sweep passes the spend tests and meets Frz's premise and guard (caps and seals apart). -/
set_option linter.deprecated false
namespace WitnessLedger.Par
variable {W : Type} {P : Par W}
/-- What the validity rules read beyond the spend tests. -/
structure Br (P : Par W) where
  (br Rs price : ℕ → ℕ)
  bytes : P.Sd → List P.Ent → Bool → ℕ
  /-- no expiry, no tp; parts in range -/
  plain : P.Rest → Prop
  fits : List P.Ent → Prop
  Rs16 : ∀ b, Rs b ≤ 16
  pos : ∀ b, 0 < price b
  big : ∀ s ps p, 0 < bytes s ps p
  mono : ∀ s ps p, bytes s ps p ≤ bytes s ps true
  noid : ∀ x, plain x → P.tins x = []
  /-- V refuses nothing else -/
  ok : ∀ t (s : P.Sd) ps l fee, s.br = br t → plain s.rest → s.vbal = 0 → fits ps → ps.length = s.n → min (groups s.n) (Rs s.br) ≤ s.R →
    s.R ≤ min (groups s.n) 16 → price s.br * bytes s ps (P.pb l) ≤ fee → P.ok t s ps l fee = true
/-- The tests at the seat in group g; lists says which branches the bid serves, mine which openings it rebuilds under a listed text. -/
structure Tests (B : Br P) (lists : ℕ → Prop) (mine : P.Opening → Prop) (r : P.Req) (g p : ℕ) : Prop where
  ok : r.Ok
  seated : r.Seated
  own : r.seat g = some p
  exact : ∀ j, (r.seat j).isSome ↔ j < r.file.t
  br : lists r.br
  ins : ∀ i o, r.ins i = some o → mine o
  distinct : ∀ i i' z z', r.ins i = some z → r.ins i' = some z' → z.cm = z'.cm → i = i'
  real : ∃ i o, r.ins i = some o
  id0 : P.tins r.rest = []
  parts : B.fits r.parts ∧ r.parts.length = r.n
  R : min (groups r.n) (B.Rs r.br) ≤ r.R ∧ r.R ≤ min (groups r.n) 16
  floor : B.price r.br * B.bytes r.sd r.parts true ≤ r.cap
theorem sweep (B : Br P) {V : View P} (cl : V.Clean) (nd : ¬ V.Dev) (Hon) (lists mine) (r : P.Req) (os : List P.Opening) (ps : List ℕ) (l fee : ℕ)
    (named : (∀ o ∈ os, o ∈ V.named) ∧ r.file ∈ V.files)
    (notes : ∀ o ∈ os, o.kd = r.file.kd ∧ o.Rng ∧ mine o ∧ Live V.len V.ch V.ms o ∧ ∃ β, Leaf V.ch V.ms l o.cm β)
    (apart : os.Nodup)
    -- Premise: no pair among the notes' calls
    {C} (nc : NC P C) (calls : ∀ o ∈ os, o.calls ⊆ C)
    (cite : l ≤ V.len ∧ V.len < l + P.Λ) (file : 1 ≤ r.file.t ∧ r.file.t ≤ 16 ∧ r.file.N ≤ 16)
    (few : ∀ S : Finset ℕ, (∀ q ∈ S, q < r.file.N ∧ ¬ (r.file.raw q = none ∧ Hon (r.file.Y q))) → S.card < r.file.t)
    (n : 2 ≤ r.n ∧ r.n < 2 ^ 12 ∧ os.length ≤ r.n ∧ 2 * r.file.t - 1 ≤ r.n) (v : (os.map (·.v)).sum < 2 ^ 51)
    (cap : B.price r.br * B.bytes (r.sweep os ps).sd r.parts true ≤ fee ∧ fee ≤ r.cap ∧ r.cap ≤ (os.map (·.v)).sum)
    (lmx : l ≤ r.lmax ∧ r.lmax < 2 ^ 56) (plain : B.plain r.rest) (parts : B.fits r.parts ∧ r.parts.length = r.n) (off : r.ow r.n = P.zero)
    -- Premise: R and the seating are the host's; the request names neither
    (R : r.R = max r.file.t (min (groups r.n) (B.Rs r.br)))
    -- Premise: the t seeds have t places
    (seats : ps.length = r.file.t ∧ ps.Nodup ∧ ∀ p ∈ ps, p < r.file.N ∧ r.file.raw p = none)
    -- Premise: the live branch is the NEXT block's
    (live : r.br = B.br V.len ∧ lists r.br) (ty : ∃ K, P.cap r.br l = some K ∧ P.ix l ≤ K)
    (room : r.n + (V.ms.filter (·.t + P.mat = V.len)).length ≤ P.room) (eras : P.era V.len + 1 < 2 ^ P.dE) (seq k Yf) :
    let J : Job P := ⟨r.sweep os ps, l, fee, [], [], [], seq, k, Yf⟩
    (∀ g p, ps[g]? = some p → Tests B lists mine J.r g p) ∧ (∃ p ∈ ps, Hon (r.file.Y p)) ∧ J.Premise V Hon ∧
      ∀ s, Beside V.len V.ch [] [] (V.ms ++ []) (J.form s) := by
  intro J
  have g : r.file.t ≤ groups r.n := by unfold groups; omega
  have R16 := B.Rs16 r.br
  obtain ⟨ok, st⟩ := restore r os ps n file (by omega) (fun o h => ⟨(notes o h).1, (notes o h).2.1⟩) ⟨cap.2.2, v⟩ lmx.2 off seats
  have f0 : 0 < fee := (Nat.mul_pos (B.pos _) (B.big _ _ _)).trans_le cap.1
  have ds : ∀ i i' : ℕ, ∀ z z', os[i]? = some z → os[i']? = some z' → z.cm = z'.cm → i = i' := fun i i' z z' a b e => by
    obtain rfl := opening_eq nc (calls _ (List.mem_of_getElem? a)) (calls _ (List.mem_of_getElem? b)) e
    exact (List.getElem?_inj (List.getElem?_eq_some_iff.mp a).1 apart).mp (a.trans b.symm)
  have RR : min (groups r.n) (B.Rs r.br) ≤ r.R ∧ r.R ≤ min (groups r.n) 16 := by omega
  have none : V.ch.filter (·.t = V.len) = [] := List.filter_eq_nil_iff.mpr fun x h => by simpa using (cl.valid.below x h).ne
  refine ⟨fun j p h => ⟨ok, st, h, fun j => by simp [J, Req.sweep, ← seats.1], live.2, fun i o h => (notes o (List.mem_of_getElem? h)).2.2.1, ds, ?_,
    B.noid _ plain, parts, RR, cap.1.trans cap.2.1⟩, ?_, ⟨⟨ok, st, cite.1, cite.2, lmx.1, ty, f0, cap.2.1,
    fun i _ z h => (notes z (List.mem_of_getElem? h)).2.2.2.2, fun i _ i' _ => ds i i'⟩, eras,
    fun i _ z h => ⟨named.1 z (List.mem_of_getElem? h), named.2⟩, fun i _ z h x hx j S a => few S fun q hq => ⟨(a q hq).1, ?_⟩, by simp [J]⟩,
    fun s => ⟨?_, by simp, by simp [slots], ?_, eras, B.ok _ _ _ _ _ live.1 plain rfl parts.1 parts.2 RR.1 RR.2
      ((Nat.mul_le_mul_left _ (B.mono _ _ _)).trans cap.1)⟩⟩
  · cases os with
    | nil => simp at cap; omega
    | cons o _ => exact ⟨0, o, rfl⟩
  · by_contra c
    have := few ps.toFinset fun q hq => ⟨(seats.2.2 q (by simpa using hq)).1, fun h => c ⟨q, by simpa using hq, h.2⟩⟩
    rw [List.toFinset_card_of_nodup seats.2.1] at this; omega
  · refine (a q hq).2.resolve_right fun ⟨y, lg, em, c⟩ => nd ⟨x, hx, _, lg, em.symm, ?_⟩
    by_cases e : x.f.sd = y.sd
    · obtain ⟨o, b, -⟩ := Option.map_eq_some_iff.mp c
      have m := List.mem_of_getElem? h
      exact .inr (.inr (.inr (.inr ⟨z, named.1 z m, j, by rw [e]; exact ((cl.approved _ lg).ins j o b).1, .inl ⟨c, .inr (notes z m).2.2.2.1⟩⟩)))
    · exact .inl (.inl e)
  · have V0 := cl.valid
    simp only [List.append_nil]
    refine ⟨V0.sorted, fun x h => (V0.below x h).trans (Nat.lt_succ_self _), V0.each, V0.names,
      fun m h => ⟨(V0.mints m h).1.trans (Nat.lt_succ_self _), (V0.mints m h).2⟩, V0.places, fun t h => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact V0.room t h
    · simp only [load, none]; simp at room ⊢; omega
  · simp only [load, List.filter_append, none, List.append_nil]
    simpa [J, Job.form, Req.form, Req.sd, Req.sweep] using room
/-- The hypotheses of `sweep`, in its order. -/
structure SweepHyp (B : Br P) (V : View P) (Hon : P.Yt → Prop) (lists : ℕ → Prop) (mine : P.Opening → Prop) (r : P.Req) (os : List P.Opening)
    (ps : List ℕ) (l fee : ℕ) (C : List P.Cl) : Prop where
  cl : V.Clean
  nd : ¬ V.Dev
  named : (∀ o ∈ os, o ∈ V.named) ∧ r.file ∈ V.files
  notes : ∀ o ∈ os, o.kd = r.file.kd ∧ o.Rng ∧ mine o ∧ Live V.len V.ch V.ms o ∧ ∃ β, Leaf V.ch V.ms l o.cm β
  apart : os.Nodup
  nc : NC P C
  calls : ∀ o ∈ os, o.calls ⊆ C
  cite : l ≤ V.len ∧ V.len < l + P.Λ
  file : 1 ≤ r.file.t ∧ r.file.t ≤ 16 ∧ r.file.N ≤ 16
  few : ∀ S : Finset ℕ, (∀ q ∈ S, q < r.file.N ∧ ¬ (r.file.raw q = none ∧ Hon (r.file.Y q))) → S.card < r.file.t
  n : 2 ≤ r.n ∧ r.n < 2 ^ 12 ∧ os.length ≤ r.n ∧ 2 * r.file.t - 1 ≤ r.n
  v : (os.map (·.v)).sum < 2 ^ 51
  cap : B.price r.br * B.bytes (r.sweep os ps).sd r.parts true ≤ fee ∧ fee ≤ r.cap ∧ r.cap ≤ (os.map (·.v)).sum
  lmx : l ≤ r.lmax ∧ r.lmax < 2 ^ 56
  plain : B.plain r.rest
  parts : B.fits r.parts ∧ r.parts.length = r.n
  off : r.ow r.n = P.zero
  R : r.R = max r.file.t (min (groups r.n) (B.Rs r.br))
  seats : ps.length = r.file.t ∧ ps.Nodup ∧ ∀ p ∈ ps, p < r.file.N ∧ r.file.raw p = none
  live : r.br = B.br V.len ∧ lists r.br
  ty : ∃ K, P.cap r.br l = some K ∧ P.ix l ≤ K
  room : r.n + (V.ms.filter (·.t + P.mat = V.len)).length ≤ P.room
  eras : P.era V.len + 1 < 2 ^ P.dE
theorem SweepHyp.sweep {B : Br P} {V Hon lists mine r os ps l fee C} (h : SweepHyp B V Hon lists mine r os ps l fee C) (seq k Yf) :
    let J : Job P := ⟨r.sweep os ps, l, fee, [], [], [], seq, k, Yf⟩
    (∀ g p, ps[g]? = some p → Tests B lists mine J.r g p) ∧ (∃ p ∈ ps, Hon (r.file.Y p)) ∧ J.Premise V Hon ∧
      ∀ s, Beside V.len V.ch [] [] (V.ms ++ []) (J.form s) :=
  Par.sweep B h.cl h.nd Hon lists mine r os ps l fee h.named h.notes h.apart h.nc h.calls h.cite h.file h.few h.n h.v h.cap h.lmx h.plain h.parts h.off
    h.R h.seats h.live h.ty h.room h.eras seq k Yf
/-- With the change kept on the policy's keys, the sweep's bundle pays the whole sum, less the fee, to a note that the owner's trial credits. -/
theorem sweep_back (A : Wal P) {par vr iv sr} (r : P.Req) (os : List P.Opening) (ps : List ℕ) (s l fee) (k : A.Kept par r.file.kd vr (r.sweep os ps) iv sr)
    (le : fee ≤ (os.map (·.v)).sum) (v : (os.map (·.v)).sum < 2 ^ 51) :
    ∃ o, A.Pass0 par r.file.kd vr ((r.sweep os ps).form s l fee) o iv (os.map (·.v)).sum sr ∧ o.kd = r.file.kd ∧ o.v = (os.map (·.v)).sum - fee := by
  refine ⟨_, ⟨_, _, k.1, A.cut_enc0 _ _, rfl, (congrArg A.zw (A.i4 ..)).trans (A.zw_wz _ v), (A.i3 ..).symm, le, v, rfl, ?_⟩, rfl, rfl⟩
  show (r.sweep os ps).out fee 0 = _
  rw [Req.out, k.2]; rfl
end WitnessLedger.Par
#print axioms WitnessLedger.Par.sweep
#print axioms WitnessLedger.Par.SweepHyp.sweep
#print axioms WitnessLedger.Par.sweep_back
