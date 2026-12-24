import Base.Prog
/-! The names under which `Games/Rational` reads the programs of note 000010, which note 000007 and the machine part of note 000001 import. -/
namespace Games.Rational
export Skel (Dist Prog Step Table look lazy lsum ind)
export Skel.Dist (E_bind E_pure E_map E_congr E_mono E_zero_dist unif Pr)
export Skel.Prog (map run via wrap Budget E_run_bind E_run_map)
end Games.Rational
