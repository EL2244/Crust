import FourierGrowth.Examples
import FourierGrowth.Forrelation
import FourierGrowth.Generators
import FourierGrowth.Mass.Limit
import FourierGrowth.Triangulated.ShortestPath
/-!
# Fourier growth of polynomials, from stability conditions

Every statement of `Statements.lean`, with its proof. To follow the main argument, read `Mass/Conclusion.lean`, then
`Mass/Norm.lean`, then `Existence.lean`.
-/
namespace FourierGrowth

example : MatrixGrowth := matrix_growth
example : PolynomialGrowth := polynomial_growth
example : NoisyPolynomialIsRandomParity := noisy_polynomial_is_random_parity
example : RadiusBounds := radius_bounds
example : ConjecturesEquivalent := conjectures_equivalent
example : CircuitGrowth := circuit_growth
example : SmallBiasPlusNoise := small_bias_plus_noise
example : GeneratorFromGrowth := generator_from_growth
example : GeneratorForPolynomials := generator_for_polynomials
example : GeneratorForCircuits := generator_for_circuits
example : PolylogarithmicSeed := polylogarithmic_seed
example : ForrelationNeedsGrowth := forrelation_needs_growth
example : ForrelationHardForCircuits := forrelation_hard_for_circuits
example : ForrelationEasyForQuantum := forrelation_easy_for_quantum
example : MultifoldHardForCircuits := multifold_hard_for_circuits
example : MultifoldEasyForQuantum := multifold_easy_for_quantum

end FourierGrowth
