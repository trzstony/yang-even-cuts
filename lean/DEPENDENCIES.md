# Dependency graph (initial; pending obligations are not Lean assumptions)

- Foundations (determinant coordinate space, numerical constants, flat paired coefficients)
- Exterior (graded wedge, signs, frame action, Hodge, CAR) <- Foundations
- FlatAttainment (paired embedding, count, maximum equations) <- Exterior
- Density (antisymmetric embedding, mixed partial trace, Rayleigh, factorial ratio) <- Exterior, FlatAttainment, Rigidity
- Weighted (§2) <- Exterior
- Rotations (§3) <- Weighted
- Concentration (§4) <- Exterior, Weighted
- Wick (§5) <- Rotations, Concentration
- CommonPair (§6) <- Wick, Concentration
- Transport (§7) <- CommonPair, Weighted
- Inverse (§8) <- Weighted, Rotations
- Powers (§9) <- Inverse, Transport
- Sectors (§10) <- Weighted, Exterior
- Multiplication (§11) <- CommonPair, Powers
- Rigidity (§12) <- Powers, Sectors, Multiplication, Transport
- Main <- Rigidity, FlatAttainment, Density

This is a planning graph, not a list of verified modules. Only explicitly checked results are marked in DOT-COVERAGE.md.

## Checked graph at first-session checkpoint
Arithmetic (Init.Omega) independent.
Foundations (mathlib) independent: exact numeric constant and determinant coordinate types.
FlatCounting ← Foundations.
ScalarEstimates ← Foundations.
PairedEmbedding ← Foundations.
CutSplits ← Foundations.
Statements ← Foundations (open target proposition definition, not theorem).
YangEvenCuts imports all seven. Scripts/Audit imports YangEvenCuts and audits project namespace/private declarations.
PairSigns ← PairedEmbedding. All integrated modules rebuilt and audited.
PairedWedge ← PairSigns, Statements: actual exterior multiplication compatible with paired convolution.
PairedPowers ← PairedWedge, CutSplits, FlatCounting: exact factorial powers.
FlatAttainment ← PairedPowers: actual norm, flat paired volume and lower bound.
CoordinateFrame ← FlatAttainment: standard orthonormal common-frame witness.
GramRayleigh ← CutSplits, Statements: pure coordinate Gram positivity, quadratic form, exact inner-product variational maximum.
WedgeRayleigh ← GramRayleigh: exact wedge overlap and pure cut variational identity.
FockCAR ← Foundations: coordinate full Fock creators and removals; all canonical same/distinct anticommutators.
FockAdjoint ← FockCAR; PairOperators ← FockAdjoint.
ReusedSingularPair ← Mathlib (MIT port, isolated plane; full normal form open).
ReusedPairScalar ← Foundations (MIT port, exact Y bridge).
ReusedHilbertFock ← FockAdjoint, Mathlib (MIT setup, exact coordinate bridges).
WeightedPairCommutator ← ReusedHilbertFock, PairOperators, PairedEmbedding.
PairCommutatorNorm ← WeightedPairCommutator (vector contraction).
AntisymTensor ← CoordinateFrame (physical ordered tensor determinant basis/isometry; pending current revision).
MixedDensity ← WedgeRayleigh, Mathlib.Analysis.InnerProductSpace.Positive (pending).
MixedDensity ← WedgeRayleigh, Mathlib Positive (verified; actual determinant formula).
DensitySpectrum ← MixedDensity, Mathlib Matrix Spectrum (verified).
AlternatingSpace ← AntisymTensor (verified inverse/range).
Hodge ← WedgeRayleigh (verified complementary pairing/variation).
PhysicalTrace ← AlternatingSpace, MixedDensity (verified physical trace/PSD/support).
CutShuffle ← PhysicalTrace, Mathlib Perm Fin (verified cross-inversion sign).
CutFactor ← CutShuffle (needs latest build).
PhysicalDetBridge ← CutFactor (needs build).
IteratedPairComm ← PairCommutatorNorm (verified sl₂ relations, contractions).
PairIterateBound ← IteratedPairComm (checked exact arbitrary iterate bound).
QuadraticRankOne ← ReusedHilbertFock (verified quantitative rank-one contradiction).
CutFactor verified all ordered-particle tensor coordinates and sqrt-binomial normalizer.
PhysicalDetBridge targeted build verified actual physicalCut_bridge for arbitrary PSD trace-one density, via linear decomposition and right tensor isometry.
PhysicalSpectrum ← PhysicalDetBridge, DensitySpectrum (checked nonzero eigenvalue iff).
SkewNormalForm ← ReusedSingularPair, Matrix.Block (checked full unitary skew congruence).
SkewExterior ← SkewNormalForm, CoordinateFrame (checked degree-two skew coefficient bridge).
SkewFrame ← SkewExterior (checked actual orthonormal frame decomposition).
SkewNorm ← SkewFrame, CutFactor (pending latest checked norm factor).
FrameWeights ← SkewNorm (pending plane tensor orthogonality and weighted norm).
SpectralSeparation ← Mathlib Spectrum/Adjoint (checked singular peak and dimension-free inverse).
SpectralBlockIterate ← SpectralSeparation (checked iterative separated and sum inverse).
WickContractionCost ← WedgeRayleigh, CoordinateFrame (checked family cost).
TransportIntegrals ← Mathlib integral basic (checked both actual uniform integrals).
BandWordBounds ← PairIterateBound (generic algebra single bounded movement).
BandWordAnalytic ← BandWordBounds (verified invariant subspace word estimate).
PairSpectralBands ← BandWordAnalytic, SpectralSeparation (actual spectral bands).
IteratedNExpansion ← BandWordBounds (exact expansion and count).
ExpansionInvariants ← IteratedNExpansion (pending latest build).
OrderedPowerODE ← BandWordAnalytic, Mathlib deriv (checked exact finite ODE).
FrameCAR ← FrameWeights, PairIterateBound (verified rotated CAR).
GenericPairCAR ← FrameCAR, BandWordBounds (verified generic pair triple and contraction).
TwoFormLowerBridge ← FrameCAR (pending compile; not in root).
GenericPairIterate ← GenericPairCAR (verified arbitrary rotated CAR weighted iterates).
TwoFormLowerBridge ← FrameCAR (verified exact skew contraction in paired frame).
TwoFormCommutator ← TwoFormLowerBridge, GenericPairIterate (actual unit form norm bound).
MultiTokenBounds ← ExpansionInvariants (verified mixed normal ordering).
IteratedNBound ← MultiTokenBounds, PairSpectralBands (verified 40^h coefficient).
BandProjection ← PairSpectralBands, SpectralBlockIterate (actual band blocks).
BandDecayScalar ← Mathlib (verified explicit h choice and rate).
BandOffDiagonal ← BandProjection, IteratedNBound, BandDecayScalar (checked).
BandAdjoint ← BandProjection (checked adjoints);
BandOffDiagonalBoth ← BandAdjoint, BandOffDiagonal (checked both directions).
GramSquareRoot ← BandProjection (checked actual D).
GradeFock ← FrameCAR (checked embedding and singleton creation).
TwoFormNilpotent ← TwoFormLowerBridge (checked actual n+1 nilpotence).
BandDCommutator ← GramSquareRoot, BandOffDiagonalBoth (pending).
BandDDecay ← BandDCommutator (verified near/far D blocks).
BandPartition ← GramSquareRoot (verified spectral partition and norm).
BandSchur ← BandPartition (weighted finite sum).
GeometricBandSchur ← BandSchur (verified geometric row/col).
DCommExponential ← BandDDecay, GeometricBandSchur (full D decay/global norm).
ExponentialSandwich ← GramSquareRoot, Mathlib calculus/integral (verified sandwich and band exponential).
ExpDuhamel ← ExponentialSandwich (pending).
ExpBandCommutator ← ExpDuhamel, DCommExponential (pending).
NilpotentComparison ← OrderedPowerODE (verified differential residual comparison).
CoshScalarBounds ← Mathlib hyperbolic (verified).
CoshQuadratic ← ExponentialSandwich, NilpotentComparison (pending latest build).
ExpDuhamel ← ExponentialSandwich (verified).
ExpBandCommutator ← ExpDuhamel, DCommExponential (verified).
SpectralDiagAlgebra ← GramSquareRoot (verified).
CoshConjugation ← ExpBandCommutator, CoshQuadratic, CoshScalarBounds, SpectralDiagAlgebra (verified).
WeightedBandNorms ← SpectralDiagAlgebra, DCommExponential (verified).
WeightedConjugation ← CoshConjugation, WeightedBandNorms (verified).
OrderedComparisonAssembly ← CoshQuadratic, CoshScalarBounds (verified conditional comparison).
ConjugationResidual ← WeightedConjugation (checking).
CoshResidualAssembly ← ConjugationResidual, OrderedComparisonAssembly, TwoFormCommutator, TwoFormNilpotent (checking; endpoint not yet verified).
ConjugationResidual ← WeightedConjugation (now verified).
CoshResidualAssembly ← ConjugationResidual, OrderedComparisonAssembly, TwoFormCommutator, TwoFormNilpotent (full Lemma 4.1 verified).
PolarizedBound ← Mathlib real/complex Hilbert polarization (verified).
TwoFormPolarization ← TwoFormCommutator, PolarizedBound, GramRayleigh (actual mixed norm).
MixedContractionComm ← TwoFormPolarization (arbitrary even pairs commute).
VolumeMultilinear ← Statements (actual wedge/volume linearity).
HessianMaximum ← Mathlib real inner product and one-sided filter limits.
VolumeHessian ← VolumeMultilinear, HessianMaximum, GramRayleigh (actual real trilinear variation).
HessianBlocks ← HessianMaximum, Mathlib Riesz duality/adjoint (actual slot maps).
HessianGap ← HessianBlocks (all maximizing-line complement).
HessianOperator ← HessianGap, Mathlib L2 product (actual block self-adjoint operator).
HessianContraction ← HessianOperator, VolumeHessian (contraction and simple top eigenvalue).
VolumeHessianOperator ← HessianContraction (actual normalized complex volume Hessian, checked).
WeightedHessian ← HessianOperator (weighted row averaging).
ConcentrationMoments ← Mathlib exponential series (finite spectral moments).
RankOneMoments ← CoshResidualAssembly, ConcentrationMoments (under build).
RankOneMoments ← CoshResidualAssembly, ConcentrationMoments (checked).
ShuffleAlgebra ← Foundations (verified disjoint-union cocycle and graded swap).
WedgeConvolution ← ShuffleAlgebra, GradeFock, VolumeMultilinear (actual convolution associativity).
GradedWedgeAlgebra ← WedgeConvolution (actual wedge associativity and commutativity).
TwoFormCreation ← GradedWedgeAlgebra, TwoFormPolarization (actual adjoint wedge).
TwoFormGradeOperators ← TwoFormCreation (actual graded contraction and adjoint).
VolumeTransfer ← TwoFormCreation (actual power transfer).
SlotIntertwiner ← HessianBlocks (Riesz transfer).
GradePowerTransfer ← VolumeTransfer, SlotIntertwiner, VolumeHessian (physical power/slot map).
GradePowerAdjoint ← GradePowerTransfer, TwoFormGradeOperators (actual full Fock power identities).
ScaledOrderTransfer ← GradePowerAdjoint, CoshResidualAssembly (normalized sum).
PhysicalOrderTransfer ← ScaledOrderTransfer (verified physical exponential transfer).
VolumeSymmetry ← GradePowerTransfer (verified even permutability).
WeightedGradeHessian ← HessianOperator, WeightedHessian, PhysicalOrderTransfer (checking).
WeightedGradeHessian ← HessianOperator, WeightedHessian, PhysicalOrderTransfer (verified).
GradeExponentialWeight ← WeightedGradeHessian, RankOneMoments (checking).
SpectralCommute ← RankOneMoments (arbitrary Gram commutation preserved).
GradeSpectralInvariant ← SpectralCommute, PhysicalOrderTransfer (true grade projection).
VolumeMaximum ← VolumeSymmetry, Mathlib compactness (attained exact maximum).
MaximumTransfer ← VolumeMaximum, PhysicalOrderTransfer (exact F ratio).
RealComplexification ← Mathlib Euclidean matrix operators (real/imag and eigenline).
GradeExponentialWeight ← WeightedGradeHessian, RankOneMoments (verified).
GradeGramD ← GradeSpectralInvariant, GradePowerTransfer (true real grade D and exp).
ComplexSpectralSandwich ← RealComplexification (actual complex matrix conjugation).
ConcentrationStrip ← Mathlib Hadamard three-lines and Schwarz (verified analytic estimate).
AnalyticSandwichBound ← ComplexSpectralSandwich, ConcentrationStrip (checking).
MaximumSymmetry ← MaximumTransfer (attained maxima even permutation).
MaximumAttainment ← MaximumSymmetry, FlatAttainment (F positive, maximizing phase).
VolumeSlotPermutations ← MaximumSymmetry, VolumeHessianOperator (all six actual blocks).
TransferConstant ← MaximumAttainment (finite K_*).
PhysicalWeightedHessian ← VolumeSlotPermutations, TransferConstant, GradeExponentialWeight (verified actual weighted S).
GradeGramExpNorm ← GradeGramD, GradeExponentialWeight (grade exp exact norm).
BlockDiagonalD ← HessianOperator (real direct sum diagonal).
RealSpectralCoordinates ← RealComplexification, Mathlib real spectrum (checked).
HessianDiagonalization ← BlockDiagonalD, GradeGramExpNorm, RealSpectralCoordinates (actual D eigenbasis).
AnalyticSandwichBound ← ComplexSpectralSandwich, ConcentrationStrip (full operator difference checked).
PerturbedEigenline ← BandAdjoint, QuadraticRankOne (checked projection norm product).
AnalyticRankOne ← AnalyticSandwichBound, PerturbedEigenline (actual conjugated eigenvectors).
ComplexificationGap ← RealComplexification, PerturbedEigenline (actual complex gap).
RealConjugation ← RealSpectralCoordinates, ComplexSpectralSandwich, ComplexificationGap (checking).
RealConcentrationAssembly ← RealConjugation, AnalyticRankOne (checking).
PhysicalConcentrationProduct ← PhysicalWeightedHessian, HessianDiagonalization, RealConcentrationAssembly (checking).

Fourteenth session:
RealConjugation, RealConcentrationAssembly now checked in root.
JointConcentrationMoments ← ConcentrationMoments (joint exact mixture and per-slot bounds).
GradeConcentrationMoments ← GradeGramExpNorm, RankOneMoments (actual slot means/norm).
PhysicalMomentAssembly ← HessianDiagonalization, GradeConcentrationMoments, JointConcentrationMoments (actual product → moments).
GramMomentError ← RankOneMoments (normalized D², variance norms and center comparison).
GramFourthError ← GramMomentError (fourth-moment residual).
SlotMomentError ← GramFourthError, GradeConcentrationMoments (explicit constants).
ActualSlotMomentError ← SlotMomentError, PhysicalMomentAssembly (grade identification).
ConcentrationScale ← TransferConstant, CoshResidualAssembly, ConcentrationStrip (exact scale).
ConcentrationScaleUpper ← ConcentrationScale (upper radius).
PhysicalConcentrationWeighted ← PhysicalWeightedHessian, HessianDiagonalization (checking).
PhysicalConcentrationProduct ← PhysicalConcentrationWeighted, RealConcentrationAssembly (checking).
PhysicalConcentrationMoments ← PhysicalConcentrationProduct, PhysicalMomentAssembly (checking).
GramPolarization ← GramFourthError (checking).

Fifteenth session:
GramPolarization now audited in root.
NormalizedContraction ← GramPolarization, TwoFormPolarization, MixedContractionComm.
ContractionErrorScaling ← NormalizedContraction, VolumeHessian.
PairGramOperator ← NormalizedContraction, VolumeHessian.
PairGramCoordinates ← PairGramOperator (exact conjugate entries).
QuantitativeRankTwo ← ContractionErrorScaling, QuadraticRankOne.
PairGramRankBound ← PairGramOperator, QuantitativeRankTwo.
PhysicalSlotBundle ← ActualSlotMomentError, NormalizedContraction, ContractionErrorScaling.
PhysicalSlotRank ← PhysicalSlotBundle, PairGramRankBound.
PhysicalConcentrationWeighted now verified with directly rewritten actual weighted square inequality.
PairGramMatrixBridge ← PairGramCoordinates (checking).
PhysicalConcentrationEndpoint ← PhysicalConcentrationMoments, PhysicalSlotRank, ConcentrationScaleUpper (checking).

Sixteenth session:
TriangleWeights ← real square root and scalar arithmetic.
DilationScalars ← TriangleWeights (exact triangle and 2×2 block factorization).
EnvelopeTransfer ← Mathlib continuous mul_log and MVT.
EnvelopeEntropy ← EnvelopeTransfer (actual fraction W formula).
EnvelopeTransferDiscrete ← EnvelopeTransfer, TransferConstant (actual R ratios).
EnvelopeTransferMax ← EnvelopeTransferDiscrete, MaximumSymmetry (F≤W → K_* bound).
EnvelopeStirling ← EnvelopeTransfer, Foundations, pinned Mathlib Stirling and π bounds.
EnvelopeRatioBound ← EnvelopeStirling, EnvelopeTransferMax.
DirectGramAnalyticConcentration ← HessianDiagonalization, RealConcentrationAssembly (checked actual family).
OneBodyScalar ← elementary real differentiation (checking).

Seventeenth session:
PhysicalNormalizedHessian ← VolumeHessianOperator, MaximumAttainment (checked).
PhysicalConcentrationProduct ← PhysicalNormalizedHessian, DirectGramAnalyticConcentration, PhysicalConcentrationWeighted (checked).
PhysicalConcentrationMoments ← PhysicalConcentrationProduct, PhysicalMomentAssembly (checked).
PhysicalConcentrationEndpoint ← PhysicalConcentrationMoments, PhysicalSlotRank, ConcentrationScaleUpper (checked).
ConcentrationLemma42 ← PhysicalConcentrationEndpoint, ConcentrationSigmaBounds (targeted checked).
TwoCopyTensor ← ReusedHilbertFock, Mathlib Kronecker/Euclidean matrix.
TwoCopyCAR ← TwoCopyTensor, GenericPairCAR.
FockDiagonalWeight ← TwoCopyTensor.
TwoCopyRotationAlgebra ← GenericPairCAR, DilationScalars.
TwoCopyDilationFactor ← TwoCopyRotationAlgebra.
TwoCopyOccupation ← TwoCopyCAR, TwoCopyDilationFactor, FockDiagonalWeight.
TwoCopyLocalCommute ← TwoCopyOccupation.
NilpotentProduct ← Mathlib nilpotent exponential, noncommProd.
TwoCopyFiniteExp ← TwoCopyCAR, NilpotentProduct.
TwoCopyDilationProduct ← TwoCopyLocalCommute.
TwoCopyGlobalFactor ← TwoCopyDilationProduct, TwoCopyFiniteExp (checking).

Eighteenth session:
TwoCopyCreationExp ← TwoCopyFiniteExp.
TwoCopyGlobalFactor ← TwoCopyDilationProduct, TwoCopyCreationExp (checked).
TwoCopySubsetExp ← TwoCopyCreationExp, Mathlib Finset powerset.
TwoCopyRemovalCoordinates ← TwoCopySubsetExp, TwoCopyOccupation.
TwoCopyWeightedExpansion ← TwoCopyRemovalCoordinates, GradeFock.
TwoCopyExchange ← TwoCopyLocalCommute, TwoCopyOccupation.
TwoCopyExchangeGeneral ← TwoCopyExchange.
TwoCopyExchangeCoordinates ← TwoCopyExchangeGeneral, TwoCopyRemovalCoordinates.
ExchangeLocalWeights ← TwoCopyExchangeGeneral.
ExchangeShuffleSign ← TwoCopyRemovalCoordinates, GradeFock, ShuffleAlgebra.
ExchangeReturnParity ← ExchangeShuffleSign (checked).
ExchangeSwapSets ← ExchangeReturnParity, TwoCopyExchangeCoordinates (checked).

Nineteenth session:
ExchangeProductExpansion ← ExchangeSwapSets.
ExchangeGlobalExpansion ← ExchangeProductExpansion.
ExchangeLabelEquiv ← ExchangeGlobalExpansion.
ExchangeMaskWeights ← ExchangeLabelEquiv, ExchangeLocalWeights.
ExchangeMaskSign ← ExchangeMaskWeights.
ExchangeContractionSquare ← ExchangeMaskWeights, TwoCopyWeightedExpansion.
ExchangeReindex ← ExchangeContractionSquare, ExchangeMaskSign.
ExchangeNormReturn ← ExchangeReindex (rotation endpoint checked).
WedgeOverlapSign ← ExchangeMaskSign.
WeightedOverlapScalars ← ExchangeContractionSquare, TwoCopyGlobalFactor.
WedgeOverlapExpansion ← ExchangeReindex, WedgeOverlapSign.
WeightedOverlapBound ← WeightedOverlapScalars, ExchangeNormReturn (checked).
WedgeOverlapReindex ← WedgeOverlapExpansion (checked).
WedgeOverlapCollapse ← WedgeOverlapReindex (checked).

Twentieth session:
WedgeMaskSign ← WedgeOverlapCollapse.
WedgeMaskEquiv ← WedgeMaskSign.
WedgeFockNorm ← WedgeMaskEquiv, GradedWedgeAlgebra.
WeightedWedgeHomogeneous ← WedgeFockNorm, WeightedOverlapBound (checked).
WedgeFockBilinear ← WeightedWedgeHomogeneous.
EvenFockPieces ← WedgeFockBilinear.
WeightedWedgePolynomial ← EvenFockPieces (checked).
BlockSetEquiv ← WeightedWedgeHomogeneous.
BlockShuffle ← BlockSetEquiv.
BlockFockTensor ← BlockShuffle, EvenFockPieces.
BlockWedgeTensor ← BlockFockTensor (checked).
TensorPowerWedge ← BlockWedgeTensor, WeightedWedgePolynomial, Mathlib specific limits (checked).

Twenty-first session:
EnvelopeFractionWeights ← TensorPowerWedge, EnvelopeEntropy.
EnvelopeTopPairing ← EnvelopeFractionWeights, VolumeTransfer.
EnvelopeExactConstant ← EnvelopeFractionWeights.
EnvelopeMaximum ← EnvelopeTopPairing, EnvelopeExactConstant, EnvelopeRatioBound.
EnvelopeEndpoint ← EnvelopeMaximum.
ActualConcentrationScale ← EnvelopeEndpoint, ConcentrationLemma42.
FractionMerge ← EnvelopeTopPairing.
ManyFractionVolume ← FractionMerge (checked).
OneBodyTaylor ← OneBodyScalar, Mathlib mean value.
OneBodyParameters ← EnvelopeFractionWeights, OneBodyTaylor.
OneBodyStart ← OneBodyParameters (checking).

Twenty-second session:
OneBodyStart ← OneBodyParameters.
OneBodyExtension ← OneBodyStart.
OneBodyExtendedTaylor ← OneBodyExtension.
OneBodyTiltWeights ← OneBodyExtendedTaylor.
OneBodyBaseline ← OneBodyStart, EnvelopeExactConstant.
OneBodyGradeWeight ← EnvelopeEndpoint, GradeGramD, OneBodyParameters.
OneBodyWeightedSlot ← OneBodyGradeWeight.
OneBodyWeightNorm ← OneBodyGradeWeight.
OneBodyInterior ← OneBodyWeightNorm, OneBodyWeightedSlot, OneBodyBaseline, OneBodyTiltWeights (checking).
OneBodyClipInterior ← OneBodyExtendedTaylor (checking).
OneBodyInterior ← OneBodyWeightNorm, OneBodyWeightedSlot, OneBodyBaseline, OneBodyTiltWeights.
OneBodyClipInterior ← OneBodyExtendedTaylor.
OneBodyAllTilts ← OneBodyInterior, OneBodyClipInterior.
OneBodyMiddle ← OneBodyAllTilts, MaximumSymmetry, EnvelopeTransferMax.
ComplexRotationReturn ← ExchangeNormReturn (complex conjugation on second copy).
RotationGramCoeff ← ComplexRotationReturn, EnvelopeTopPairing, WickContractionCost.
RotationGramSymmetry ← RotationGramCoeff (checking).
RotationReturnPolynomial ← RotationGramSymmetry (checking).
RotationGramSymmetry ← RotationGramCoeff (verified).
RotationParticleGram ← RotationGramSymmetry (verified).
RotationReturnPolynomial ← RotationGramSymmetry (grouped norm verified; combined return checking).
RotationReturnPolynomial ← RotationGramSymmetry, ComplexRotationReturn (verified grouped norm and combined return).
PhysicalBlockOperators ← BlockFockTensor, TwoCopyExchangeCoordinates, ExchangeShuffleSign.
PhysicalRotationGauge ← PhysicalBlockOperators, RotationReturnPolynomial.
PhysicalRotationReturn ← PhysicalRotationGauge, RotationParticleGram.
RotationAngles ← PhysicalRotationReturn, Mathlib trigonometric basic.
HodgeMove ← ExchangeShuffleSign, Hodge.
DoubleHodge ← HodgeMove, ComplexRotationReturn.
HodgePairCreation ← DoubleHodge, TwoCopyExchangeCoordinates.
HodgeCreationExp ← HodgePairCreation.
CreationStartNorm ← HodgeCreationExp, RotationAngles (checking).
CreationStartNorm ← HodgeCreationExp, RotationAngles (verified).
HodgeRotation ← CreationStartNorm, HodgeMove, DoubleHodge.
PhysicalPairCreation ← HodgeRotation, PhysicalRotationGauge.
PhysicalStartingState ← PhysicalPairCreation.
PhysicalCreationWedge ← PhysicalStartingState, BlockWedgeTensor.
PhysicalGaussian ← PhysicalCreationWedge, FractionMerge.
StartingStateProduct ← PhysicalGaussian.
StartingStateEven ← StartingStateProduct.
StartingStateBound ← StartingStateEven, TensorPowerWedge.
StartingTriangle ← TriangleWeights, EnvelopeFractionWeights.
StartingTriangleWeights ← StartingTriangle, WeightedOverlapScalars (checking).
StartingStateNormalized ← StartingStateBound (checking).
StartingTriangleWeights ← StartingTriangle, WeightedOverlapScalars (verified).
StartingStateNormalized ← StartingStateBound (verified).
StartingScalarCancellation ← StartingTriangleWeights, EnvelopeExactConstant.
StartingEnvelopeCancel ← StartingScalarCancellation, StartingStateNormalized.
StartingScale ← StartingStateProduct.
MaximizingPairHodge ← OneBodyWeightedSlot, HessianGap, HodgeRotation.
StartingEnvelopeBound ← StartingEnvelopeCancel, StartingScale.
StartingMaxBound ← StartingEnvelopeBound, MaximizingPairHodge.
StartingReturnPolynomial ← StartingMaxBound, RotationParticleGram.
StartingNumeric ← StartingScalarCancellation.
StartingEndpoint ← StartingReturnPolynomial, StartingNumeric.
StartingReturnLower ← StartingEnvelopeBound, EnvelopeEndpoint.
StartingAngleBound ← StartingReturnLower, StartingEndpoint (checking).
StartingAngleBound ← StartingReturnLower, StartingEndpoint (verified).
MajoranaCAR ← GenericPairCAR, TwoCopyTensor.
MajoranaWords ← MajoranaCAR.
MajoranaCharacters ← MajoranaWords, Mathlib matrix trace.
MajoranaBasis ← MajoranaCharacters, Mathlib finite dimension.
MajoranaParity ← MajoranaWords, EnvelopeTopPairing.
MajoranaMoments ← MajoranaParity.
MajoranaProjector ← MajoranaBasis, MajoranaMoments (checking).
MajoranaMomentOverlap ← MajoranaProjector (checking).
MajoranaProjector ← MajoranaBasis, MajoranaMoments (verified).
MajoranaMomentOverlap ← MajoranaProjector (verified).
MajoranaDoubled ← MajoranaMomentOverlap, RotationAngles.
MajoranaBlockAction ← MajoranaDoubled.
MajoranaRotationProduct ← MajoranaDoubled, TwoCopySubsetExp.
MajoranaReturn ← MajoranaBlockAction, MajoranaRotationProduct.
MajoranaMomentDilation ← MajoranaReturn, ManyFractionVolume.
MajoranaManyBound ← MajoranaMomentDilation (verified).
MajoranaPullback ← MajoranaReturn (same-label action and distinct-label commutation verified).
MajoranaMixing ← MajoranaPullback.
MajoranaMixedExpansion ← MajoranaMixing.
MajoranaOutputProjection ← MajoranaMixing.
MajoranaTwoOutput ← MajoranaMixedExpansion, MajoranaOutputProjection, MajoranaManyBound.
MajoranaParityMixing ← MajoranaTwoOutput.
MajoranaParityExpansion ← MajoranaParityMixing.
MajoranaOutputMoments ← MajoranaParityExpansion (verified).
MajoranaHistory ← MajoranaOutputMoments, PhysicalCreationWedge.
MajoranaHistoryWeights ← MajoranaHistory.
MajoranaRightParity ← MajoranaHistoryWeights.
MajoranaCompression ← MajoranaRightParity.
MajoranaHistoryCompression ← MajoranaCompression.
MajoranaPowerJensen ← MajoranaHistoryCompression, Mathlib convexity and Jensen.
MajoranaRepeatBound ← MajoranaPowerJensen, MajoranaManyBound.
MajoranaHomogeneousReturn ← MajoranaReturn, StartingAngleBound.
MajoranaZeroRows ← MajoranaRepeatBound.
MajoranaSmallAngleNumeric ← MajoranaRepeatBound, MajoranaHomogeneousReturn (verified).
MajoranaSmallAngleIndices ← MajoranaSmallAngleNumeric.
MajoranaSmallAngleSelection ← MajoranaSmallAngleIndices.
MajoranaSmallAngleEndpoint ← MajoranaSmallAngleSelection, StartingAngleBound.
PrimitiveMatrixCAR ← HodgePairCreation, MajoranaSmallAngleEndpoint.
PrimitiveGramPowers ← PrimitiveMatrixCAR.
PrimitiveGramIdentity ← PrimitiveGramPowers, RotationGramCoeff.
PrimitiveRaised ← PrimitiveMatrixCAR (verified).
PrimitiveRaisedOrthogonality ← PrimitiveRaised (verified).
PrimitiveProjection ← PrimitiveRaisedOrthogonality, PrimitiveGramIdentity.
PrimitiveExpansionCoefficients ← PrimitiveProjection.
PrimitiveGramExpansion ← PrimitiveExpansionCoefficients.
PrimitiveLevelSpan ← PrimitiveGramExpansion.
PrimitiveRatioBounds ← PrimitiveGramExpansion.
PrimitiveNormalized ← PrimitiveRatioBounds.
PrimitiveRatioLowerExp ← PrimitiveNormalized.
PrimitiveBinomial ← MajoranaSmallAngleEndpoint.
PrimitiveBinomialMoments ← PrimitiveBinomial.
PrimitiveBinomialMode ← PrimitiveBinomialMoments.
PrimitiveBinomialModeBound ← PrimitiveBinomialMode (verified).
PrimitiveSectorBound ← PrimitiveBinomialModeBound, PrimitiveNormalized, PrimitiveRatioLowerExp (checking).
PrimitiveBinomialModeBound ← PrimitiveBinomialMode (verified).
PrimitiveSectorBound ← PrimitiveBinomialModeBound, PrimitiveNormalized, PrimitiveRatioLowerExp (verified).
PrimitiveEUpper ← PrimitiveSectorBound.
PrimitiveBinomialLocalization ← PrimitiveEUpper.
PrimitiveLocalizationSteps ← PrimitiveBinomialLocalization.
PrimitiveLocalizationNumeric ← PrimitiveLocalizationSteps.
PrimitiveLocalizationEndpoint ← PrimitiveLocalizationNumeric.
PrimitiveLocalizationEventually ← PrimitiveLocalizationEndpoint.
WickLabels ← PrimitiveMatrixCAR, WickContractionCost.
WickWords ← WickLabels.
WickNormalOrder ← WickWords.
WickTriple ← WickNormalOrder.
WickListContraction ← WickWords.
WickHeadAlternation ← WickListContraction.
WickAlternation ← WickHeadAlternation.
WickMove ← WickAlternation.
WickGradedComm ← WickAlternation.
WickContractionAppend ← WickListContraction.
WickRightRecurrence ← WickGradedComm, WickMove, WickContractionAppend.
WickCrossMatching ← WickContractionAppend.
WickCrossDerivatives ← WickCrossMatching.
WickCrossProduct ← WickCrossDerivatives, WickRightRecurrence.
WickCrossScaled ← WickCrossProduct (verified).
WickCrossInverse ← WickCrossScaled (verified).
WickFock ← WickCrossInverse, PhysicalCreationWedge.
WickSortedWords ← WickFock, WickContractionAppend.
WickFockRecurrence ← WickSortedWords.
WickExteriorWord ← WickFockRecurrence.
WickCostBounds ← WickFock, WickContractionCost.
WickCoefficientProduct ← WickExteriorWord, WickCostBounds.
WickCrossSubsets ← WickExteriorWord.
WickSubsetPhase ← WickCrossSubsets.
WickPhaseClosed ← WickSubsetPhase.
WickMultiContract ← WickPhaseClosed, WickCoefficientProduct.
WickLeftContract ← WickMultiContract.
WickBilinear ← WickLeftContract.
WickSortedSubset ← WickBilinear.
WickOrderedAdjoint ← WickSortedSubset.
WickRegroup ← WickSortedSubset.
WickAnnPermutation ← WickOrderedAdjoint.
WickSharp ← WickOrderedAdjoint.
WickExactCost ← WickAnnPermutation, WickRegroup.
WickExactFormula ← WickRegroup.
WickCommutatorFirst ← WickExactFormula, StartingStateProduct.
WickResidualGrade ← WickExactCost.
WickGradeLoss ← WickResidualGrade, WickExactFormula.
WickDoubleCost ← WickGradeLoss, WickCommutatorFirst.
WickDoubleFormula ← WickDoubleCost.
WickSharpBasis ← WickSharp, WickAnnPermutation, WickGradeLoss.
WickSharpGrade ← WickSharpBasis.
WickSharpWords ← WickSharpGrade.
WickSharpDerivative ← WickSharpWords.
WickOddFirst ← WickSharpDerivative, WickDoubleFormula.
WickOddSplit ← WickOddFirst.
WickOddInverse ← WickOddSplit.
WickOddCost ← WickOddFirst (using WickDoubleCost and sharp isometry).
PhysicalOrderedAnn ← WickAnnPermutation, physical Fock wedge.
PhysicalAnnMass ← PhysicalOrderedAnn.
WickNormalBlock ← PhysicalAnnMass, WickNormalOrder, BlockSetEquiv.
WickNormalComponent ← WickNormalBlock.
WickNormalSupport ← WickNormalComponent.
WickOmega ← WickSharpDerivative, PhysicalPairCreation.
WickExpCommutator ← WickOmega, Mathlib nilpotent exponential.
WickCovarianceExp ← WickExpCommutator.
WickCovarianceIdentity ← WickCovarianceExp.
WickNormalDecomp ← WickNormalSupport, BlockSetEquiv.
WickNormalBound ← WickNormalDecomp.
WickOmegaIndex ← WickOmega, PhysicalAnnMass.
WickOmegaMass ← WickOmegaIndex.
WickOmegaBound ← WickOmegaMass.
WickPhysicalDerivative ← WickOmega, WickOddFirst.
WickDerivativeMatrix ← WickPhysicalDerivative.
WickPhysicalLower ← WickDerivativeMatrix, SkewNorm.
WickCovDerivative ← WickDerivativeMatrix, WickCostBounds.
WickCovDerivativeSkew ← WickCovDerivative, WickPhysicalLower.
WickOmegaGrade ← WickOmegaBound, WickCovarianceIdentity.
WickOmegaPowers ← WickOmegaGrade, WickNormalSupport.
WickCrudeNumeric ← WickNormalBound, WickOmegaPowers.
WickCrudeBound ← WickCrudeNumeric.
WickDifferentialAux ← WickCovDerivativeSkew.
WickDifferential ← WickDifferentialAux.
WickAuxNorm ← WickDifferential, WickNormalBound.
CommExpSeries ← Mathlib normed algebra exponential/operator multiplication.
WickConjugationSeries ← CommExpSeries, WickDifferential.
WickPhysicalAnnMass ← WickAuxNorm, WickOmegaMass.
WickLowerNorm ← WickPhysicalAnnMass.
WickDerivativePieces ← WickLowerNorm, WickCrudeBound.
WickDerivativeIterate ← WickDerivativePieces.
WickDerivativeBound ← WickDerivativeIterate.
WickConjugationBound ← WickConjugationSeries.
WickOneBodyExpBand ← WickConjugationBound, WickAuxNorm.
WickOneBodyWeight ← WickOneBodyExpBand, WickDerivativeBound.
WickCommBinomial ← WickDifferential.
WickFiniteConvolution ← WickDerivativeBound.
WickFactorialWeight ← WickFiniteConvolution, FlatCounting.
WickOrderedSequence ← WickFactorialWeight, OrderedPowerODE, WickCommBinomial.
WickOrderedWeight ← WickOrderedSequence, WickOneBodyWeight.
WickDegreeBand ← WickCrudeBound.
WickLowerExpWeight ← WickOrderedWeight, CoshResidualAssembly, RankOneMoments.
WickStableWords ← WickDegreeBand, WickOneBodyWeight.
WickStableClass ← WickStableWords.
WickStableNumeric ← WickStableClass, Mathlib real rpow/log and floor.
WickStableFactor ← WickStableNumeric.
FrameExteriorAction ← FrameCAR, PhysicalCreationWedge, TwoFormCreation.
FrameExteriorBasis ← FrameExteriorAction, GenericPairCAR, PhysicalOrderedAnn.
FrameExteriorOrthonormal ← FrameExteriorBasis.
FrameExteriorSign ← FrameExteriorOrthonormal, actual CAR and Reused.sg_insert.
FrameExteriorMap ← FrameExteriorSign, FrameExteriorOrthonormal, Fock delta expansion.
FrameExteriorWedge ← FrameExteriorMap, WedgeFockNorm.
FrameExteriorForms ← FrameExteriorWedge.
FrameExteriorVolume ← FrameExteriorForms, VolumeTransfer.
FrameOneBodyEigen ← FrameExteriorBasis, WickPhysicalDerivative, Mathlib Hermitian spectral theorem.
FrameOneBodyTrace ← FrameOneBodyEigen, WickDerivativeMatrix.
FrameOneBodyExp ← FrameOneBodyEigen, WickOneBodyWeight.
WickStablePhysical ← WickStableFactor, WickLowerExpWeight, WickOneBodyWeight.
WickStableEndpoint ← WickStablePhysical, WickStableNumeric, WickStableClass.
FrameOneBodyNorm ← FrameOneBodyTrace, FrameOneBodyExp, FrameExteriorForms, WickStablePhysical, OneBodyMiddle.
FrameMaxPhase ← FrameExteriorVolume, MaximumAttainment.
FrameOneBodySquareNorm ← FrameOneBodyNorm.
FrameOneBodyMax ← FrameOneBodySquareNorm, FrameMaxPhase, OneBodyMiddle.
PairPerpBound ← PairGramMatrixBridge, symmetric_power_quadratic.
WickInitialExp ← WickStablePhysical, ConcentrationLemma42.
WickInitialNumeric ← ActualConcentrationScale, OneBodyParameters.
WickInitialTests ← FrameOneBodyMax, PairPerpBound, WickInitialExp, WickInitialNumeric.
WickInitialScale ← WickInitialNumeric, WickStableNumeric.
WickInitialAlphaBounds ← WickInitialScale.
WickInitialMembership ← WickInitialTests, WickInitialScale.
WickInitialClassActual ← WickInitialMembership.
WickInitialScaleConditions ← WickInitialAlphaBounds, WickInitialClassActual.
WickInitialHScale ← WickInitialScaleConditions.
WickInitialEventual ← WickInitialHScale, WickStableEndpoint.
WickTestTail ← ConcentrationMoments.
WickTestGramRMS ← WickTestTail, WickInitialExp, WickFiniteConvolution, ConjugationResidual.
WickClassPairRMS ← WickStableEndpoint, WickTestGramRMS.
WickTestRMSScale ← WickInitialAlphaBounds.
WickBaseNumeric ← WickTestRMSScale.
WickBasePair ← WickClassPairRMS, WickBaseNumeric.
WickTestSymmRMS ← FrameOneBodyExp, WickTestTail, MajoranaPowerJensen.
WickQuadraticBlocks ← WickNormalBound, WickDerivativeMatrix.
WickQuadraticSpace ← WickQuadraticBlocks.
WickMixedLinear ← WickQuadraticBlocks, FrameOneBodyTrace.
WickClassOneBodyRMS ← WickClassPairRMS, WickTestSymmRMS.
WickMixedBound ← WickMixedLinear.
WickQuadraticOperators ← WickQuadraticBlocks, TwoFormCreation.
WickBasePairScaled ← WickBasePair, ContractionErrorScaling.
WickBaseAggregate ← WickQuadraticSpace, WickQuadraticOperators, WickMixedBound, WickClassOneBodyRMS, WickBasePairScaled.
FrameExteriorAnn ← FrameExteriorForms.
PairOccupation ← PhysicalAnnMass, PairedEmbedding.
PairOccupationFrame ← PairOccupation, FrameExteriorAnn, TwoFormLowerBridge, NormalizedContraction.
PairOccupationActual ← PairOccupationFrame, WickInitialEventual.
WickBaseOrthogonal ← WickQuadraticSpace.
WickBaseEndpoint ← WickBaseAggregate, WickBaseOrthogonal, WickBasePair.
WickBaseSharp ← WickQuadraticOperators, WickSharpWords, WickQuadraticSpace.
WickBaseScale ← WickBaseEndpoint.
WickBaseLinear ← WickBaseScale, WickOddFirst.
WickInductionScale ← WickBaseScale.
WickDropRatios ← WickInductionScale.
WickSwapCost ← WickDropRatios.
WickContinuation ← WickStableEndpoint.
WickContinuationNumeric ← WickContinuation.
WickContinuationPhysical ← WickContinuationNumeric.
WickPreceding ← WickDropRatios, WickBaseLinear.
WickFamilyMoments ← WickInductionScale.
WickSwapNumeric ← WickSwapCost, WickStableNumeric.
WickFamilyMomentBound ← WickFamilyMoments.
WickResidualNormalize ← WickPreceding, WickDoubleFormula.
WickLossIndex ← WickDoubleFormula.
WickDoubleResidual ← WickResidualNormalize.
WickLossSum ← WickLossIndex, WickDoubleResidual.
WickSwapExpansion ← WickLossSum, WickSwapNumeric.
WickSwapWeightBound ← WickSwapExpansion.
WickGaussianScalar ← WickFamilyMomentBound, Mathlib.Analysis.SpecialFunctions.Gamma.Basic, Mathlib.Analysis.SpecialFunctions.Integrals.Basic.
WickFamilyPermutation ← WickFamilyMoments, Mathlib.GroupTheory.Perm.DomMulAct.
WickGaussianPermutation ← WickGaussianScalar, WickFamilyPermutation.
WickSwapEndpoint ← WickSwapWeightBound.
WickSymmetricMoment ← WickGaussianPermutation.
WickGaussianPolar ← WickGaussianScalar, Mathlib.MeasureTheory.Integral.Prod.
WickGaussianPolarMoment ← WickGaussianPolar, Mathlib.MeasureTheory.Integral.Pi.
WickSampleAmplitude ← WickSymmetricMoment.
WickGaussianVectorMoment ← WickSampleAmplitude, WickGaussianPolarMoment.
WickOrthonormalCombination ← WickContinuationPhysical, WickPreceding.
WickFamilyWordPointwise ← WickOrthonormalCombination.
WickGaussianNormMoment ← WickGaussianVectorMoment.
WickFamilySymmetricBound ← WickGaussianNormMoment.
WickOperatorPower ← WickGaussianVectorMoment, WickSampleAmplitude, WickContinuationPhysical.
WickGaussianPointwise ← WickOperatorPower, WickFamilySymmetricBound.
WickFamilySymmetricPhysical ← WickFamilyWordPointwise, WickGaussianPointwise.
WickMarkedNumeric ← WickFamilySymmetricPhysical, Mathlib.Analysis.Complex.ExponentialBounds.
WickMarkedSorting ← WickSwapEndpoint.
WickIndependentExpectation ← WickFamilySymmetricPhysical.
WickMarkedSortedNumeric ← WickMarkedNumeric.
WickMarkedSorted ← WickIndependentExpectation, WickMarkedNumeric.
WickMarkedTelescoping ← WickMarkedSorting, WickIndependentExpectation.
WickMarkedTokens ← WickMarkedTelescoping.
WickMarkedConditionalError ← WickIndependentExpectation.
WickMarkedBudget ← WickMarkedSortedNumeric, WickMarkedTelescoping.
WickMarkedJensen ← WickMarkedSortedNumeric, MajoranaPowerJensen, WickIndependentExpectation.
WickSortedPhysical ← WickMarkedSorted, WickFamilySymmetricPhysical.
WickMarkedInductionStep ← WickMarkedBudget.
WickPrecedingAdmissible ← WickSwapEndpoint.
WickPrecedingDataSwap ← WickPrecedingAdmissible.
WickMarkedResidualTokens ← WickMarkedTokens.
WickMarkedResidualValid ← WickMarkedResidualTokens.
WickMarkedLocalSwap ← WickMarkedResidualValid, WickPrecedingDataSwap, WickMarkedConditionalError.
WickMarkedTarget ← WickMarkedResidualValid.
WickMarkedActualInduction ← WickMarkedLocalSwap, WickMarkedTarget, WickMarkedInductionStep.
WickMarkedSampleReindex ← WickIndependentExpectation.
WickSortedTargetEval ← WickMarkedTarget, WickMarkedPower, WickMarkedSampleReindex, WickMarkedSorted.
WickSortedTargetAverage ← WickSortedTargetEval.
WickMarkedPairValid ← WickMarkedPower, WickMarkedResidualValid.
WickMarkedPhysicalSorted ← WickSortedTargetAverage, WickSortedPhysical, WickMarkedActualInduction.
WickPositiveFamilyPhysical ← WickMarkedPhysicalSorted, WickMarkedPairValid, WickPhysical_symmetric_moment, WickMarkedJensen.
WickPositiveFamilyScale ← WickPositiveFamilyPhysical (nonnegative trace rescaling, zero trace).
WickOddNumeric ← WickSwapNumeric, WickDropRatios (odd losses ≥2).
WickExpectationProduct ← WickSwapEndpoint, WickSharp, exact adjoint.
WickOddHighIndex ← WickLossSum, WickOddCost.
WickCommExpectation ← WickExpectationProduct, WickSwapEndpoint (actual normalized expectation using lower degrees).
Pending: WickOddOneIndex ← WickExpectationProduct, WickOddCost (target build passed); WickOddOneExpect ← WickOddOneIndex; WickOddHighExpect ← WickOddHighIndex, WickExpectationProduct. Then odd anticommutator estimate from grouped cost and numeric ratio.
Update: WickOddOneIndex, WickOddOneExpect, WickOddHighExpect all passed targeted build (7079 jobs). Their grouped expectation estimates are checked; next reindex loss h=k+1 for single inverse, delete zero contribution h=1 in higher sum and combine costs.
WickOddScaleSum ← WickOddNumeric (stronger exponent), WickOddCost.
WickOddErrorExpect ← WickOddOneExpect, WickOddHighExpect (total-loss grouping).
WickOddClosure ← WickOddScaleSum, WickOddErrorExpect (refined odd anticommutator and odd induction).
WickCommScale ← WickCommExpectation, WickResidualNormalize (arbitrary coefficient norms).
WickEulerIdentity ← WickOddCost, WickFockRecurrence, WickAnnPermutation (exact weighted Euler cancellation).
WickEulerDiagonal ← WickEulerIdentity, WickSharpGrade (weighted diagonal and sharp complement).
WickEulerMass ← WickEulerDiagonal, WickDegreeBand, WickExpectationProduct.
WickEulerCS ← WickEulerIdentity, WickOddClosure (two-list Cauchy–Schwarz and actual two-contraction sum).
Pending targets: WickEulerPairing ← WickEulerDiagonal, WickCommScale (lower paired left side; no inner singular relation required for this particular equality); WickEulerMassScale ← WickEulerMass, WickStableNumeric (actual degree band); WickPeak ← WickCommScale, GradeGramD, SpectralSeparation (existing singular_peak).
WickEulerPairing ← WickEulerDiagonal, WickCommScale.
WickEulerMassScale ← WickEulerMass, WickStableNumeric.
WickEulerEndpoint ← WickEulerPairing, WickEulerMassScale, WickEulerCS.
WickEulerDouble ← WickEulerCS, WickBaseSharp, WickOrderedAdjoint (unordered basis contraction reindex).
WickEulerPairEndpoint ← WickEulerEndpoint, WickEulerDouble (actual Euler endpoint).
WickPeak ← WickCommScale, GradeGramD, SpectralSeparation (generic singular_peak specialized).
WickInverseMixedIndex ← WickOddOneIndex (mixed degree exact grouping).
WickPrecedingProduct ← WickContinuationPhysical, WickResidualNormalize.
WickInverseNumeric ← WickSwapNumeric, WickContinuationNumeric (total numerical error ≤q^(1/4)).
Pending WickInverseMixedBound, WickLeadingProduct, WickInverseTwoPhysical, WickContractOptimize.
WickInverseTwoPhysical ← WickLeadingProduct, WickInverseMixedBound, WickInverseNumeric; WickContractOptimize ← WickPeak, WickContractionCost; WickContractPhysical ← WickInverseTwoPhysical, WickContractOptimize.
WickSpectralFamily ← WickPositiveFamilyScale, Mathlib finite orthonormal basis spectral theorem (rectangular HS identity).
WickContractMap ← WickContractOptimize, WickPeak (linear column map, conjugation, trace).
WickPerpProjection ← WickSpectralFamily (orthogonal pair projector and HS decomposition).
WickContractFamily ← WickSpectralFamily, WickPerpProjection, WickContractMap, WickPositiveFamilyScale.
WickContractBridge ← WickContractMap, WickContractPhysical, WickBaseEndpoint (arbitrary perpendicular direction optimization).
WickEvenNumeric ← WickSwapNumeric, WickMarkedNumeric (explicit m,J,q tail).
Pending: WickEvenScalar, WickEvenCloseNumeric, WickEvenReduce, WickEvenFamilyBound. Then actual even closure via Euler and peak.
WickEvenScalar ← WickEvenNumeric; WickEvenCloseNumeric ← WickEvenNumeric; WickEvenReduce ← WickEvenCloseNumeric.
WickEvenFamilyBound ← WickContractFamily, WickContractBridge, WickEvenScalar.
WickEvenClosure ← WickEvenFamilyBound, WickEvenReduce, WickEulerPairEndpoint; WickFullInduction ← WickEvenClosure, WickOddClosure, base and class nesting (full degree bound).
WickPrimitiveEmbedding ← WickOmega, PrimitiveProjection, PhysicalStartingState, WickCovarianceIdentity (gauge map and cancellation).
WickPrimitivePhase ← WickNormalBlock, WickPrimitiveEmbedding (reverse word phase).
Pending WickPrimitiveEval ← WickPrimitivePhase, RotationParticleGram; WickPrimitiveBound ← WickPrimitiveEval, WickInductionScale; WickPrimitiveEventual ← WickPrimitiveBound, WickFullInduction, PairOccupationActual, WickTestRMSScale.
Pending §6: PairModeFalling (descFactorial lower), PairModeScalar (log correlation), PairModePrimitiveUpper (normalize Proposition).

Session 59 verified:
WickPrimitiveEval ← WickPrimitivePhase, RotationParticleGram (exact physical Gram expectation with unit phase).
WickPrimitiveBound ← WickPrimitiveEval, WickInductionScale (projection duality and squared norm).
WickPrimitiveEventual ← WickPrimitiveBound, WickFullInduction, PairOccupationActual, WickTestRMSScale (Proposition 5.1 on actual maximizing triple, eventual).
PairModeFalling ← PrimitiveNormalized; PairModePrimitiveUpper ← PairModeFalling, PrimitiveNormalized; PairModeScalar ← WickBaseScale; PairModeIndex ← PrimitiveLocalizationEventually, WickStableNumeric; PairModeRate ← PairModeIndex, PairModeScalar.
Pending: PairModeRecovery ← WickPrimitiveEventual, PairModePrimitiveUpper, PairModeRate; PairModeCommon ← PairModeRecovery, ConcentrationLemma42; PairModeSigma ← ActualConcentrationScale.

Session 60 verified: PairModeNumericEndpoint ← PairModeRate, PairModeScalar; PairModeRecovery ← WickPrimitiveEventual, PairModeNumericEndpoint, PairModePrimitiveUpper; PairModeCommon ← PairModeRecovery, ConcentrationLemma42; PairModeEndpoint ← PairModeCommon, PairModeSigma (6.1).
PairAffineSupport ← PairOccupationFrame, TwoFormGradeOperators; PairAffineRow ← PairAffineSupport; PairAffineMass ← PairAffineSupport, WickExpectationProduct; PairAffineFrame ← PairAffineRow, PairAffineMass (6.2); PairAffineHomogeneous ← PairAffineFrame.
PairCentralCenter ← PairModeEndpoint, PairAffineFrame; PairCentralSigma ← ActualConcentrationScale; PairCentralSpectral ← RankOneMoments, GramSquareRoot; PairCentralNormalize ← PairCentralSpectral, GradeGramD; PairCentralNumeric ← PairCentralSigma, PairModeIndex. Pending PairCentralActual and PairAffineCreation.

Session 61: PairAffineCreation ← PairAffineHomogeneous; PairCentralActual ← PairCentralCenter, PairCentralNumeric, PairCentralNormalize; PairCentralCutoff ← PairCentralActual; PairCentralEventual ← PairCentralCutoff (section 6 spectral window end to end). TransportPolarBase ← SpectralDiagAlgebra, SpectralCommute; TransportPolarCross ← TransportPolarBase; TransportPolarPower ← TransportPolarCross; TransportPhysical ← TransportPolarPower, PairAffineCreation, TwoFormCommutator; TransportDeficit ← PairAffineHomogeneous; TransportDomination ← MajoranaPowerJensen; TransportLayerNumeric ← PairAffineFrame. Pending: TransportPolarIdentities ← TransportPolarCross, TransportRefinedShift ← TransportPolarPower, TransportGradeShift ← TransportPhysical, TransportSquareRoot ← TransportPolarBase, SpectralBlockIterate.

Session 62 verified: TransportPolarIdentities ← TransportPolarCross; TransportSquareRoot ← TransportPolarBase, SpectralBlockIterate; TransportRefinedShift ← TransportPolarPower; TransportGradeShift ← TransportPhysical; TransportGradeDomination ← TransportDomination, TransportGradeShift; TransportPhysicalQuad ← TransportGradeDomination; TransportLayerConditions ← TransportLayerNumeric; TransportSignedGrade ← TransportGradeShift; TransportLayerDom ← TransportPhysicalQuad, TransportDeficit, TransportLayerNumeric; TransportLayerNorm ← TransportLayerDom; TransportOneStepAbstract ← TransportSquareRoot, TransportPolarIdentities; TransportFactorBounds ← TransportLayerConditions (target passed).
Pending TransportCentralResidual ← TransportLayerNorm, PairCentralEventual; TransportPhysicalRefine ← TransportCentralResidual, TransportLayerConditions, TransportSignedGrade, TransportRefinedShift; TransportCentralSpace ← TransportGradeDomination, PairCentralEventual; TransportCentralRoot ← TransportCentralSpace, TransportCentralResidual.

Session 63: TransportRefinedSigned ← TransportRefinedShift; TransportCentralResidual ← TransportLayerNorm, PairCentralEventual; TransportShiftH ← TransportCentralResidual, TransportLayerConditions, TransportSignedGrade; TransportPhysicalRefine ← TransportShiftH, TransportRefinedSigned. TransportScalarResidual ← TransportOneStepAbstract; TransportOneStepNumeric ← TransportFactorBounds; TransportWindowCutoff ← TransportOneStepNumeric, PairCentralNumeric; TransportWindowEventual ← TransportWindowCutoff (target pass, pending import). Pending: TransportCentralJoint ← TransportGradeDomination, PairCentralEventual, TransportCentralResidual; TransportOneStepResidual ← TransportPhysicalRefine, TransportOneStepNumeric, TransportScalarResidual; TransportOneStepActual ← TransportOneStepResidual, TransportCentralJoint. The full-space extended square-root route supersedes pending TransportCentralSpace/Root subtype route.

Session 64: TransportWindowEventual ← TransportWindowCutoff; TransportCentralJoint ← TransportGradeDomination, PairCentralEventual, TransportCentralResidual; TransportOneStepResidual ← TransportPhysicalRefine, TransportOneStepNumeric, TransportScalarResidual; TransportOneStepProjected ← TransportOneStepAbstract; TransportOneStepActual ← TransportOneStepProjected, TransportOneStepResidual, TransportCentralJoint; TransportOneStepEventual ← TransportOneStepActual, TransportWindowEventual (target pass); TransportSpectralSymbol ← TransportCentralJoint; TransportFourierRepresentation (finite spectral symbols, measure-density L1 bound); TransportSpectralExpansion ← TransportSpectralSymbol, TransportFourierRepresentation, WedgeFockBilinear, VolumeTransfer. Pending TransportLogWindow, TransportRootExp.
TransportLogWindow ← TransportSpectralSymbol (generic extended root equality, log window and inverse root estimate checked); TransportRootExp ← TransportLogWindow (physical wrapper pending); TransportVolumeBound ← TransportSpectralExpansion, MaximumTransfer, TransportGradeDomination (pending). All other session 64 modules imported.

Session 65: TransportVolumeBound ← TransportSpectralExpansion, MaximumTransfer; TransportCharacterBound ← TransportVolumeBound, TransportSignedGrade; TransportVolumeFourier ← TransportCharacterBound, TransportFourierRepresentation; TransportTiltExpansion ← TransportCharacterBound, TransportLogWindow; TransportRootExp ← TransportLogWindow (physical wrapper checked using local irreducibility); TransportVolumeExchange ← TransportVolumeBound; TransportYangRatio ← TransportOneStepActual; TransportStepFock ← TransportOneStepActual, TransportRootExp, TransportTiltExpansion; TransportSlot ← TransportStepFock, TransportYangRatio; TransportPhysicalCharacter ← TransportCharacterBound, TransportVolumeFourier; TransportPhysicalDifference ← TransportSlot, TransportVolumeExchange. GaussianCharacter target checked via pinned Mathlib Gaussian.Real/Integral.Prod and TransportFourierRepresentation; pending import. CharacterDifference ← TransportPhysicalDifference and TransportTiltExpansion, FourierDifference ← CharacterDifference and TransportVolumeFourier; pending. TransportCorrelation pending.

Session 66: TransportCharacterDifference and TransportFourierDifference ← TransportPhysicalDifference, TransportTiltExpansion, TransportVolumeFourier; TransportPhysicalSecond ← TransportPhysicalDifference, MaximumSymmetry; TransportCharacterSecond ← TransportPhysicalSecond; TransportFourierSecond ← TransportCharacterSecond; TransportGaussianCharacter ← Gaussian.Real, TransportFourierRepresentation; TransportCorrelation; TransportFourierCost ← TransportFourierRepresentation; TransportCostSupport ← TransportFourierCost, TransportVolumeFourier, TransportLogWindow; TransportGaussianMoments ← TransportGaussianCharacter, TransportFourierCost, Mathlib complexMGF derivative theorem. TransportGaussianLineCost and TransportCostGaussian target passed (pending root import). TransportGaussianPolynomial ← TransportGaussianLineCost, TransportSmoothCutoff ← SchwartzSpace.Fourier, BumpFunction.InnerProduct, TransportFourierCost (pending).

Session 67: TransportGaussianLineCost ← TransportGaussianMoments; TransportGaussianPolynomial ← TransportGaussianLineCost; TransportCostGaussian ← TransportGaussianCharacter, TransportFourierCost; TransportCostPower ← TransportFourierCost; TransportSmoothCutoff ← TransportFourierCost, Schwartz Fourier and compact bump; TransportGaussianMinScale ← TransportGaussianPolynomial, TransportSmoothCutoff, TransportCostPower, TransportCostSupport; TransportCostSeries ← TransportCostPower, Mathlib exponential series; TransportEdgeError ← TransportCostSeries; TransportActualCostEdge ← PhysicalCharacter, CharacterDifference, CostSupport, EdgeError; TransportActualCostEdgeSecond ← TransportActualCostEdge and CharacterSecond. Pending: TransportInterpolation, TransportBilinearError, TransportGaussianEdge, TransportGaussianDerivative.
TransportInterpolation and TransportBilinearError target passed; latter uses TransportEdgeError and exact bilinear coordinate symmetry/convex averaging. TransportGaussianEdge pending min-scale specialization. TransportGaussianDerivative pending real/complex derivative wrapper.

Session 68: TransportInterpolation, TransportBilinearError, TransportGaussianDerivative, TransportGaussianEdge, TransportGrid ← TransportActualCostEdgeSecond/TransportBilinearError, TransportGridBounds ← TransportGrid, TransportGridEdges ← TransportGridBounds; TransportInterpolationLipschitz ← TransportBilinearError; TransportGridAnalytic ← TransportGridEdges/GaussianEdge; TransportGridTail ← TransportGridAnalytic all integrated. TransportRayDerivative target passed, pending root import. TransportGridWindowEventual ← TransportGrid/TransportWindowEventual/ConcentrationScale pending final target; TransportSteinReal ← TransportGaussianCharacter, mathlib AbsolutelyContinuousFun, IntegralEqImproper, GaussianIntegral, derivative measurability pending.

Session 69: TransportRayDerivative, TransportGridWindowEventual, TransportSteinReal, TransportSteinGaussian integrated. TransportSteinComplex ← TransportSteinGaussian and Mathlib Rademacher; TransportSteinProduct ← TransportSteinComplex, Fubini and Rademacher on the product normal law; TransportSteinCorrelated ← TransportSteinProduct, explicit invertible triangular continuous linear map. TransportSteinPushforward ← TransportSteinCorrelated and the actual Gaussian pushforward. TransportInterpPair ← TransportInterpolationLipschitz. TransportRayIntegral ← TransportSteinCorrelated, Mathlib ParametricIntegral; TransportInterpLinear ← TransportInterpPair; both target checks passed (not yet imported).

Session 70: TransportRayIntegral and TransportInterpLinear imported; TransportScaledStein ← TransportRayIntegral, TransportSteinCorrelated; TransportRayError ← TransportScaledStein, TransportGaussianDerivative; TransportHeatCancel ← TransportRayError; TransportHeatOne ← TransportHeatCancel, TransportRayIntegral; TransportGridCoeff ← TransportGridBounds/TransportInterpLinear; TransportFiniteErrors ← TransportRayError/TransportSteinProduct; TransportFiniteIntegrals ← TransportFiniteErrors; TransportFiniteHeat ← TransportFiniteIntegrals/TransportHeatOne; TransportGridHeat ← TransportGridCoeff/TransportGridAnalytic/TransportFiniteHeat (target checked, imported). TransportGaussianMarginals target checked, pending import. TransportHeatContinuity target checked; TransportGaussianNull target checking.

Session 71: TransportGaussianNull ← TransportGaussianMarginals/TransportRayIntegral; TransportMomentBounds ← TransportGaussianMarginals/TransportRayError; TransportGaussianTailMoments ← MomentBounds/GaussianNull; TransportGridErrorAll ← GridTail; TransportErrorExpectation ← MomentBounds; TransportGridRayBound ← GridErrorAll/GridHeat/GaussianTailMoments; TransportGridRayExpectation ← GridRayBound/ErrorExpectation; TransportDerivativeNumeric ← GridErrorAll/TransportIntegrals; TransportGridHeatZero ← GridHeat/HeatContinuity; TransportFTCBound ← SteinReal/MeanValue. Pending TransportGridHeatBound ← GridRayExpectation/DerivativeNumeric; TransportHeatEnvelope ← DerivativeNumeric/TransportIntegrals.

Session 72: independent TransportStirlingSharp ← Mathlib Stirling; TransportLocalTaylor ← Mathlib Log.Deriv/MeanValue; TransportLocalSlot ← LocalTaylor; TransportMultinomialLog ← StirlingSharp/LocalSlot; TransportMultinomialLocal ← MultinomialLog; TransportRelativeError ← MultinomialLocal; TransportLocalUniform ← RelativeError. TransportGaussianHat ← Mathlib integral/Prod; TransportDensityVariation ← Mathlib Log/Trigonometric; TransportDensityCovariance ← DensityVariation. Verified independently, not root imported while restored baseline full build is running. Pending TransportHeatIntegrated ← GridHeatBound/HeatEnvelope/GridHeatZero/FTCBound.

Session 73: fresh baseline rebuild and audit passed. TransportGaussianDensityLaw ← GaussianCharacter/DensityCovariance; TransportGaussianCenteredLaw ← DensityLaw; TransportBinomialTail ← PrimitiveBinomial/LocalTaylor; TransportMultinomialMarginal ← PrimitiveBinomial/MultinomialLog; TransportRoundKernel ← GaussianHat/Interpolation; TransportRoundInterpolation ← RoundKernel; TransportRoundTail ← RoundInterpolation, Mathlib floor measurability; TransportRoundedMass ← RoundTail/GaussianCenteredLaw/RelativeError; TransportHeatEnvelope verified integrated; TransportHeatNormCombine ← DerivativeNumeric (target verified, not imported). TransportGridHeatBound refactored to use NormCombine, target checking; TransportRoundedLocal ← RoundedMass pending.

Session 74: TransportHeatSymbols ← GridRayExpectation; TransportGridHeatFormula ← GridRayExpectation; TransportHeatMoment ← HeatSymbols; TransportHeatNormCombine ← DerivativeNumeric; TransportGridHeatBound ← HeatMoment/GridHeatFormula/HeatNormCombine; TransportHeatIntegrated ← GridHeatBound/HeatEnvelope/GridHeatZero/FTCBound; TransportCovarianceParams ← Correlation/ConcentrationScale; TransportHeatScale ← HeatIntegrated/CovarianceParams/GridWindowEventual; TransportPaperHeat ← HeatScale. TransportMultinomialTriangle ← MultinomialMarginal/BinomialTail; TransportMultiTail ← MultinomialTriangle; TransportRoundedTailMass ← RoundedMass/GaussianNull/MomentBounds/MultiTail; TransportRoundedLocal ← RoundedMass; TransportDistributionMatching ← MultiTail/RoundedLocal; TransportCenteredTriangle ← MultiTail; TransportCenteredLocal ← CenteredTriangle/LocalUniform/RoundedLocal; TransportRoundedBadTail ← RoundedTailMass. All integrated; TransportRoundedUniform pending.

Session 75: TransportRoundedUniform ← RoundedLocal/LocalUniform; TransportLatticeMatch ← RoundedUniform/CenteredLocal/RoundedBadTail/DistributionMatching; TransportLatticeRate ← HeatScale; TransportPaperMatch ← LatticeMatch/LatticeRate; TransportRoundedHeat ← PaperHeat/RoundedBadTail; TransportBinomialWeight ← MultinomialLog/EnvelopeFractionWeights/FlatCounting; TransportRawGrid ← RoundedHeat/PaperMatch; TransportRawGridBound ← RawGrid; TransportHeatCharacteristic ← RawGridBound; TransportPaperWeights ← HeatCharacteristic; TransportNeighbor ← RawGridBound/MaximumAttainment; TransportNeighborGrid ← Neighbor/PaperWeights. All integrated; TransportY pending.

Session 76: TransportY ← BinomialWeight/NeighborGrid; TransportYNorm ← Y; TransportWeightedY ← YNorm/ManyFractionVolume; TransportTriangleCollapse ← CenteredTriangle; TransportRawExpectation ← HeatCharacteristic; TransportWeightedExpansion ← WeightedY/TriangleCollapse; TransportWeightedTerm ← WeightedExpansion; TransportPhysicalExpectation ← WeightedTerm/RawExpectation; TransportGridOrigin ← PhysicalExpectation; TransportPhysicalEstimate ← GridOrigin; TransportProjectionError ← VolumeBound; TransportRhoEntropy ← Neighbor/EnvelopeEndpoint; TransportIterate ← HeatScale. All integrated. TransportComparison ← PhysicalEstimate/ProjectionError/PairCentralEventual pending.

Session 77: TransportComparison ← PhysicalEstimate/ProjectionError/PairCentralEventual; TransportNeighborDrift ← Neighbor/WindowCutoff; TransportSort ← RhoEntropy; TransportSortedNeighbor ← NeighborDrift/Sort; TransportAnchoredDrift ← SortedNeighbor; TransportNearNumeric ← Comparison/Iterate/RhoEntropy; TransportNear ← NearNumeric/AnchoredDrift; TransportNearMax ← Near; TransportComparisonBundle ← Comparison; TransportChebMoments ← MomentBounds/CovarianceParams; TransportChebSelect ← ChebMoments; TransportSelection ← ComparisonBundle/NearMax/ChebSelect; TransportYSupport ← Selection; TransportNormalize ← YSupport; TransportInverseInputs ← Normalize.

Session 78: InverseGaugeParity ← PhysicalRotationReturn/ComplexRotationReturn; InversePhysicalExchangeSign ← GaugeParity; InverseMixedExpansion ← ComplexRotationReturn; InverseMixedReturn ← PhysicalExchangeSign/MixedExpansion; InverseH ← MixedReturn. InverseOverlapExpansion ← ComplexRotationReturn/WedgeOverlapExpansion; InverseOverlapReindex ← OverlapExpansion; InverseOverlapCollapse ← OverlapReindex; InverseWedgeSign ← OverlapCollapse/GaugeParity; InverseWedgeMask ← WedgeSign/WedgeMaskEquiv/MixedReturn; InverseOverlapNorm ← WedgeMask/WedgeFockNorm. InverseSignedFactor ← OverlapNorm/WeightedWedgeHomogeneous/InverseH; InverseHFactor ← SignedFactor; InverseReturnBound ← HFactor/TransportWeightedY; InverseLVolume ← ReturnBound; InverseMExpansion ← ReturnBound; InverseInitialReturn ← LVolume.

Session 79: InverseM1 ← InverseMExpansion/PhysicalOrderedAnn; InverseDegreeMean ← M1/PhysicalAnnMass/TransportNormalize; InverseToggle ← DegreeMean/MajoranaParity; InversePairStationarity ← Toggle/CAR/calculus; InversePairDerivative ← PairStationarity; InverseDampNumeric ← DegreeMean; InverseOrbit ← PairStationarity/FrameExteriorAnn/DampNumeric; InversePBounds ← Orbit; InverseDeficitNumeric ← DampNumeric/MExpansion; InverseOrbitStationary ← Orbit/PairDerivative; InverseOrbitParity ← Orbit/FrameExteriorWedge.

Session 80: InverseMode → InverseGram (actual diagonal orbit maximizer); InverseToggleReturn → InverseContraction and InverseOrbitContinuity; InverseAttenuation → actual attenuated return polynomial; InversePBounds → InverseDyadic. InversePhysicalDeficit is work in progress assembling the verified scalar bounds with the actual small-angle rotation return; not yet in root.

Session 81: actual inverse physical deficit derives from InverseAttenuation, InverseContraction and InverseDeficitNumeric. InverseRotationCre + InversePlanePolynomial + InversePlaneAction → InversePlaneReturn. InverseTensorMap + InverseModeCovariance + InverseRotationCre → InverseModeReturn. InverseModeReturn + InversePlaneReturn + InverseToggleReturn + InverseOrbitContinuity → actual orbit invariance. InverseOrbitDeficit then combines this with InverseGram, InversePBounds and InversePhysicalDeficit. InverseFreshProduct reduces final repeated-product estimate to finite good-band counts.

Session 82: InverseHistoryAngle + InverseWindowCount + InverseFreshProduct + InverseOrbitDeficit + existing actual repeated compression → InverseWindowEndpoint (Eq. invangle). InverseOperatorGroup → InverseOrbitGroupImage → InverseGroupParity → InverseGroupMixedReturn and InversePreservingOptimizer. InversePairedProduct: explicit unit paired coefficients and mode-map norm.

Session 83: InverseOddSpan → InverseOddRotation → InverseOddPlane. InverseOddCoordinates → InverseOddMode. Those with actual unitary operator group → InverseOddGroup → InverseVacuumGraph (regular annihilator graph) → InverseGraphDegreeTwo/InverseGraphForm, InverseGraphRecurrence/InverseGraphUniqueness. The regular chart classification will use existing twoForm_frame on the degree-two form and exact coefficient recursion; filled planes via closure.

Session 84: InverseGraphFrame + actual skew normal form → InverseGraphNormal → InverseGraphPairRows, InversePairSet → InverseGraphProduct → InverseGraphNormalize (regular paired-state classification). InverseVacuumDense gives density of actual regular group orbit by opposite small angles and decreasing nonzero degree. InverseFrameCompact + InversePairedCompact prove closed compact normalized paired-state set and the full even vacuum-orbit conclusion.

Session 85: InverseQuarterTurn + InverseRotationLaw → InverseReturnSymmetry; InverseWindowEndpoint → InverseDeficitRate. Those and InversePairedRecovery/InverseRecoveryScale/InverseReturnBound → InverseFirstRecovery. InverseTriangleRecovery uses actual fraction weights, wedge even commutation and inverseAngle trig formula. The final weighted-recovery assembly combines these with InverseLVolume.

Session 86: InverseLocalScalars → InverseLocalSpectrum → InverseLocalLine. InverseLocalFactorSign + InversePairedProduct → InverseLocalOccupancy → InverseLocalEntry → InverseLocalTensor (physical coefficient and local Gram). InverseLocalFrame gives mode reduction; InverseTensorSpectrum exact tensor multiplication and spectral product. InverseLocalDiagonal supplies explicit normalized local even basis where D>0.

Session 87: InverseLocalGeneral handles all signs of the even diagonal difference and degeneracy. InverseProductCoord reindexes physical wedge into normalized tensor map; InverseMatrixEnergy gives generic matrix Gram energy. InverseProductLocal + InverseTensorSpectrum → InverseProductEnergy (actual product norm and gap) using InverseProductGap logarithmic sum. InverseProductPositiveD applies summed loss to local affine line denominator; InverseLocalZCenter identifies the center ratio exactly.

Session 88: InverseProductTop identifies actual top tensor column and transfers phase distance. InverseLocalZLipschitz → InverseProductZBounds; InverseBernoulli gives exact independent half-degree moments, and InverseBernoulliWindow gives Chebyshev mean comparison. InverseDiffuseNumeric + these → InverseTopDiffuse → InverseDiffuseFrame (actual weighted volume to frame paired product and diffuse weights).

Session 89: InverseFrameExponential + InverseDiffuseFrame → InverseEventual (actual epsilon-delta inverse theorem); TransportInverseInputs + InverseEventual → InverseTransportBridge. SubsetElementary generating polynomial and exact averaging → SubsetSimplex compact maximizer, mass/deviation change → SubsetUpper and SubsetLower (finite quantitative bound). SubsetSmallDegree covers e_0/e_1.

Session 90: SubsetLower + choose/log ratio → SubsetRatio. SubsetElementary polynomial recurrence → SubsetLogConcave stronger cross-product property → SubsetInclusion exact arbitrary inclusion and negative covariance. SubsetCovRows → SubsetVariance → SubsetVarianceBound → SubsetComplexVariance. SubsetInclusionRatio and SubsetPairDifference → SubsetInclusionBound.

Session 91: SubsetOmissionNumeric + SubsetRatio → SubsetOmission. InverseWeightedPower + subset elementary mass → SubsetNormalizedPower → SubsetPairLower/SubsetPairCreation. SubsetCovRows and exact inclusion → SubsetRemainingMean; variance + actual lowering coefficients → SubsetPairLowerError. SubsetCenteredVariance + next-mean mass ratio → SubsetContractPowerBound.

Session 92: SubsetComplexPairLower → SubsetComplexPairNorm → SubsetComplexPairEstimate via conditional mean/variance and neighbor ratio. SubsetCrossSupport (unique removed coordinates) → SubsetCrossLower (actual orthogonal cross coordinate sum). SubsetTwoFormSplit combines pair and cross, SubsetPerpendicular supplies actual general coordinate bound and frame lift via SubsetFrameOperators. SubsetFramePair lifts pair creation and residual. SubsetCreationBound uses verified unit commutator, SubsetPowerScale exact scalar ratio.
SubsetPolarSelection gives a finite weighted selection and phase-distance estimate for the next grade-return argument.

Session 93: SubsetPowerScale + particleR → SubsetCentralScale. SubsetGradeProjection and SubsetExponentialGrade provide actual component decomposition; independent Bernoulli mass → SubsetBinomialWindow (central variance and mass); these with SubsetPolarSelection → SubsetTransportSelect. TransportPolarIdentities → SubsetPolarApprox → SubsetPolarTelescope. SubsetClipLog supplies quantitative clipped phase. Grade affine bound and central intertwining → SubsetGradeOperator; SubsetShiftExpect expectation comparison. SubsetOrthogonalSplit and SubsetAlignmentNumeric support alignment and scaled residuals. SubsetPhaseUndo not imported pending build.

Session 94: SubsetPhaseUndo verifies central support, exact inverse and residual. SubsetCentralWindow, SubsetCentralDiffuse, SubsetCentralOperators and SubsetCentralUniform provide explicit window rates and uniform bounds; SubsetCentralSelection and SubsetCentralExpect with SubsetAlignment → SubsetCentralAlignment. SubsetShiftResidual gives actual scaled residuals; SubsetPolarUniform and SubsetShiftOverlap → SubsetReturnGrade (abstract physical return given uniform step bounds). SubsetGradePolar and SubsetCentralPolarStep are pending unimported glue.

Session 95: GradePolarCaps and GradePolar complete actual operator/adjoint graded residual bounds. SubsetCentralPolarStep uses those and common phase; SubsetCentralReturn assembles actual finite return with clipped spectral phase. SubsetReturnRates and SubsetReturnCompare give continuous error majorants, SubsetReturnCutoff provides scalar thresholds, SubsetGradeReturnEventual chains Sections 7–9 into original grade close to diffuse power for actual maximizing triple. SubsetReverseDiffuse proves backward π-to-weight deviation. SubsetOneBodyDiagonal identifies the actual one-body Gram in paired frame.

Session 96: SubsetOneBodyVariance exact diagonal centered variance from actual coefficients and subsetLinearVariance. SubsetOneBodySingles → SubsetOneBodyOffdiag via support injection and per-coordinate Cauchy–Schwarz → SubsetOneBodyOffdiagNorm actual coordinate Hermitian covariance. SubsetOneBodyExpect pending (trace form mean bridge).

Session 97: SubsetOneBodyExpect + FrameWeights + FrameOneBodyTrace → SubsetFrameGram (unitary matrix and physical Gram), SubsetFrameOneBody → SubsetFrameCovariance (actual operator conjugation and trace). SubsetCenteredCloseness and covariance → SubsetGramCloseness. SubsetBestCompact → SubsetBestMap (continuous normalized power and compact max); SubsetGramDeviation + SubsetReverseDiffuse → SubsetBestQualify. SubsetBestPhase + SubsetGramTriangle + SubsetBestQualify + SubsetBestMap → SubsetBestGlobal. Next use SubsetGradeReturnEventual + SubsetInclusionBound to obtain actual maximizing global power and tangent.

Session 98: SubsetBestQuantitative (qualifying phase / HS control and reverse diffusivity) + SubsetGradeReturnEventual + SubsetCentralDiffuse and SubsetInclusionBound → SubsetBestEventual. SubsetTangentPower computes actual real derivative of exterior powers, SubsetTangentGlobal extends optimum to all unnormalized two-forms, SubsetTangentStationary proves real derivative equation and SubsetTangentEndpoint uses both u and iu to get exact complex orthogonality. SubsetTangentSectors proves mask/paired wedge commutation; SubsetTangentEventual lifts this back from chosen actual frame, closes Section 9 core. SectorYangRatios and SectorPairedScalar furnish Section 10.1 scalar induction and equality loss.

Session 99: SectorPairedFinite and SectorPairedNumeric → SectorPairedInduction (finite-set sharp bound), SectorPairedBridge via IntoCut, SectorPairedEqualityNumeric → SectorPairedEqualitySplit → SectorPairedUniform. SectorPatterns → SectorBlockWedge (actual sign + convolution) → SectorBlockNorm (mask coefficient reindex) → SectorPairedGeneral (sharp arbitrary factor) → SectorPairedStrict (strict nonempty-single loss). Physical equality forces all paired by summation.

Session 100: SectorPhaseExchange → SectorPhaseConnectivity → SectorPhaseFactor/PhaseCommon (exact cocycle and all three slot ratios). SectorTriplePairing, SectorTripleSum, SectorPhaseSum → SectorTriplePhaseActual (actual maximizing volume yields constant unit phase product). SectorPhasePower and SectorTripleCommonEndpoint recover actual coordinate-frame flat powers. SectorThreeRatio exact degree-q split estimates.

Session 101: SectorFillNorm → SectorFillWedge → SectorFillWeighted → SectorPureBound via ManyFractionVolume; SectorPureScalar → SectorPureOptimized. SectorColorLabels gives disjoint P/A and B identity; SectorColorCount → SectorColorExact supplies exact constrained color count. SectorColorSigns independent sign average. Retention/Strip/Twirl pending.

Session 102: SectorColorRetention + SectorColorExact → SectorColorUniform (actual uniform exact binomial count). SectorColorStrip recovers full sets via each label and proves exact sum-of-squares preservation. SectorColorTwirl → matching phase factor. SectorThreeCost → SectorColorArray (paired finite array bound + disjoint q grouping + Cauchy–Schwarz). SectorColorRebuild → SectorColorSignErase → SectorColorExpansion (full/pure coordinate expansion). Reindex/average volume pending before final grouped estimate.
Session 102 addendum: SectorColorReindex (left inverse and exact stripped term), SectorColorAverage (pure skeleton matching and termwise phase cube), SectorColorAverageVolume (actual averaged pure volume and restricted pure bound). Next global full-to-grouped pure determinant bijection.

Session 103: SectorColorRestore + SectorColorGrouping (actual full/pure nonzero support bijection) + SectorColorArrayReindex + SectorColorFullAverage → SectorColorGroupedBound → SectorThreeEndpoint (Eq. three exact physical inequality). StringSecondSingular uses PairAffineHomogeneous and actual graded contraction/creation adjoint and power orthogonality; StringScale proves exact scalar normalization; StringMaps → StringNormalized proves both Eq. string identities. Next second exterior power and transport, deflation and extension.

Session 104: StringArea → StringAreaPhysical → StringTransport (actual Gram areas and contraction defect instead of separate SVD), StringComparable → StringPartners (quantitative phase recovery plus physical log gap). StringAdjacentLoss → StringReverse → StringIntervalScalar → StringIntervalPrefix (actual normalized prefix selection). StringDeflateScalar obtains exact deletion ratio and numeric B bound. Remaining actual deflation and bidirectional extension precede Section 12.

Session 105: StringDeflateReindex (finite pullback, paired block norm/wedge) → StringDeflateInner → StringDeflateTangent → StringDeflateOperator / StringDeflateBound (actual one-mask estimate). StringDeflateLocalWeight (actual deleted simplex and avoidance law) plus StringDeflateSum (orthogonal output sum) supports uniform physical deflation.
Session 105 addendum: StringDeflateUniform uses existing SubsetOmission, deleted local weights and actual one-mask estimate → StringDeflateEndpoint using mask sum. Actual Eq. deflate with finite error controlled by previous diffuse estimates.

Session 106: StringWalk uses StringReverse, StringIntervalRatio and StringIntervalScalar → StringWalkPhysical; StringAdjoint + StringWalkPhysical → StringExtendEndpoints → StringExtendInterval → StringExtendWedge → StringExtendRate (actual short interval Eq. extend). RigidityScalar checks factorial cocycle and higher-singles geometric sum. RigidityComparableScalar direct weighted Laplacian gap pending.
Session 106 addendum: RigidityComparableScalar derives actual weighted Rayleigh gap algebraically from w_i²=r_i(n-r_i), a_ij w_i w_j=r_i r_j. This replaces compactness of the limiting three-by-three matrices with explicit β.

Session 107: RigidityDual and RigidityIndex → RigidityMaskBound, RigidityReference → RigidityQuadraticCost / RigidityQuadraticSum → RigidityTangent / RigidityQuadraticReference / RigidityQuadraticImproved. Actual maximum and volume expansion in RigidityComparableAssembly, actual orthogonal decomposition RigiditySplit. RigiditySeparatedLoss derives exponential index decay from the exact Yang decrement. Comparable contradiction pending integration.

Session 108: RigidityWeightedLossScalar → RigidityWeightedLoss with exact matched singles inner and finite range extension. RigidityShiftCost extends RigidityDual with even involution and physical Eq. shiftcost; RigidityTail → RigiditySeparatedPhysical with RigiditySeparatedScalar, actual need and high tail. RigidityShiftSum derives finite offset CS, RigidityHigherSum → RigidityHigherPhysical sums actual j>=2 low region. RigidityZeroLoss establishes strict Δ, RigidityLowDecompose → RigiditySeparatedAssembly splits all terms; RigidityOneError / OneZero handle both j=1 replacement errors. Main j=1 shifted terms and asymptotic glue pending.

Session 109: RigidityExtendMaps → RigidityShiftedY / ShiftedYSum and RigidityShiftedZ / ShiftedZSum (both exact cocycles, actual normalized wedge and adjoint terms, finite offsets). RigidityDeflateRate derives c_K≤6/(K+1); RigiditySingleAssembly → RigiditySeparatedContradiction. RigiditySeparatedCutoff and RigidityDeficitRate provide numeric/floor bounds. RigidityStringBridge connects actual short string extension; RigiditySeparatedEndpoint uses both actual deflate and extend, then finite contradiction. RigiditySeparatedLimit proves numeric eventual hypotheses for fixed K with vanishing errors.

Session 110: TransportComparisonBundleAll replaces maximizing_positive_phase selection with supplied arbitrary HilbertForm triple; propagate exact embedding equalities through TransportSelectionAll → SubsetGradeReturnAll → SubsetBestAll → SubsetTangentAll. RigidityFrameBridge and CoordinateData translate actual arbitrary maximizers and stationarity to chosen coordinate frame. RigidityPairedFinish recovers common frame and exact scalar equality. RigidityReferencePerturb, ComparableReferences, ComparableEndpoint assemble comparable physical exclusion; RigidityDiffuseString and StringPartners provide actual near and partner estimates, normalized split.

Session 111: RigidityComparableLimit derives gamma and limiting deflation/error bounds; RigidityBadSequence uses RigidityAllMax (uniform positive-phase maximizing triples paired in some frame) negation, actual universal coordinate data and rho bound to construct RigidityBadDatum. RigiditySequenceLimits proves actual diffuse and residual convergence; RigiditySeparatedData phase-aligns dual and selects normalized P,a; RigidityPowerLimit controls fixed-multiple powers and extension reciprocal normalization. Both branch instantiations remain.

Session 112: RigidityComparableSequence and RigiditySeparatedSequence (with RigidityReindex) use actual bad data, eventual scalar/power/partner estimates and quantitative physical contradictions. RigidityAllMaxTheorem eliminates every bad sequence and supplies uniform threshold. RigidityCommonFrame proves arbitrary-frame flat covariance and exact value, TripleYangTheorem derives original TripleYangClaim (sharp_yang_triple, axiom check passed). SharpYangWedge and SharpYangPermutation derive normSq wedge sharp bounds and common-frame equality for every permutation, via exact top variational identity and physical triple permutation. Remaining physical mixed-state corollary and coverage.

Session 113: SharpYangDensitySpectral (physical eigenvalue bridge, PSD slack and equality) → SharpYangDensityAttainment (actual paired Q product, exact overlap, actual physical top eigenvalue) → SharpYangB26 (literal binomial factor and all mixed states) → SharpYangProportional and SharpYangPhysicalSupport. CopyContractionPowers extends PrimitiveGramIdentity to general left homogeneous grade and actual divided powers; AlternatingContraction uses exact reindexing of overlapFourTerm to prove the original displayed alternating squared-contraction sum. PAPER-CROSSWALK.md begins literal final audit.

Session 114: RigidityDeflateExactRate imports RigidityDeflateRate and RigidityPowerLimit (sharp physical deflate coefficient and actual separated sequence limit); NormalOrderMin imports PhysicalOrderedAnn, ShuffleAlgebra (ordered CAR recursion and exact sign); NormalOrderTermRecurrence imports NormalOrderMin (common contracted minimum). Remaining CAR sum induction depends on these helpers. §2–3 exact declaration mappings added to PAPER-CROSSWALK.md.

Session 115: NormalOrderRetained → NormalOrderSum (complete exact CAR normal-order formula). MajoranaRowRealization ← MajoranaZeroRows (every normalized finite first row with nonnegative initial coefficient); MajoranaMultiProjection ← MajoranaMixing (arbitrary remainder dimensions and first-row pullback independence). InverseToggleSU2 and InversePlaneChart ← InverseOddPlane (true Fock-coordinate toggle matrices and exact chart coefficient identity). Global arbitrary orthogonal mixing bridge still open.

Session 116: MajoranaMultiLift → MajoranaMultiExpansion → MajoranaMultiRows; MajoranaMultiPhysical supplies actual right-lift coordinates; MajoranaMultiRowPhysical combines the full physical row moment and probability. MajoranaAnyFrame generalizes earlier exterior frame unitaries to arbitrary finite dimension; MajoranaOrthogonalMix uses this and actual orbital equivalence to derive both parts of (3.4) for arbitrary real orthogonal row matrices. All seven imported and audited.

Session 117: ContourResolvent ← PerturbedEigenline, InverseEvenPhaseFactor ← InverseToggleSU2, PublicEndpointExact ← SharpYangPhysicalSupport. Two old subtype prototypes TransportCentralSpace and TransportCentralRoot, marked superseded in session 63, are outside the verified project; every remaining source module is explicitly root imported. Actual transport uses verified full-space square-root/central residual route.

Session 118: FlatHodgeComplement ← PublicEndpointExact; internally uses frame covariance, pairedMul_const_eq, exact coordinate normalization, Hodge pairing and Hilbert-space orthogonal remainder. All 1194 source modules imported explicitly; source-level dependency edges are visible in each module's import list.
