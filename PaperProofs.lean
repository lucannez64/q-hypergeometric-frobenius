import PaperProofs.RadialIntegrality
import PaperProofs.IntegralCriterion
import PaperProofs.OrbitBlocks
import PaperProofs.InitialDisk
import PaperProofs.AnalyticFrame
import PaperProofs.TateComparison
import PaperProofs.Schwarzian
import PaperProofs.AnalyticLimits
import PaperProofs.CommutingShears
import PaperProofs.CyclotomicIntegrality
import PaperProofs.HeineTransport
import PaperProofs.LatticeDichotomy
import PaperProofs.PoleClearingAndObstructions
import PaperProofs.ShiraiJet
import PaperProofs.Fundamental
import PaperProofs.Bidisk
import PaperProofs.IntegralFrame
import PaperProofs.Foreign
import PaperProofs.Boundary
import PaperProofs.ClosedDisk
import PaperProofs.RestrictedPeriod
import PaperProofs.TateLog
import PaperProofs.Cusp
import PaperProofs.LogLimit
import PaperProofs.GaussPeriod
import PaperProofs.GaussComparison
import PaperProofs.GaussWeight
import PaperProofs.GaussClearing
import PaperProofs.GaussRestriction
import PaperProofs.GaussOverlap
import PaperProofs.RigidGluing
import PaperProofs.TateIsomorphism

-- RigidGluing
#print axioms PaperProofs.RigidGluing.overlapSection_unit_and_eq
#print axioms PaperProofs.RigidGluing.clearedSection_frobenius
#print axioms PaperProofs.RigidGluing.reesMatrix_det_isUnit
#print axioms PaperProofs.RigidGluing.rees_factorization

-- TateIsomorphism
#print axioms PaperProofs.TateIsomorphism.toShort_eq
#print axioms PaperProofs.TateIsomorphism.scale_shortForm
#print axioms PaperProofs.TateIsomorphism.disc_identity
#print axioms PaperProofs.TateIsomorphism.isomorphic_of_equal_j_and_c6_square
#print axioms PaperProofs.TateIsomorphism.connection_V0_match

-- GaussPeriod
#print axioms PaperProofs.GaussPeriod.step
#print axioms PaperProofs.GaussPeriod.expand
#print axioms PaperProofs.GaussPeriod.small
#print axioms PaperProofs.GaussPeriod.close
#print axioms PaperProofs.GaussPeriod.estimates
#print axioms PaperProofs.GaussPeriod.rising_bound
#print axioms PaperProofs.GaussPeriod.pow_bound
#print axioms PaperProofs.GaussPeriod.correction_bound
#print axioms PaperProofs.GaussPeriod.bound
#print axioms PaperProofs.GaussPeriod.normal

-- GaussComparison
#print axioms PaperProofs.GaussComparison.image
#print axioms PaperProofs.GaussComparison.term_eq
#print axioms PaperProofs.GaussComparison.frac_eq
#print axioms PaperProofs.GaussComparison.correction_eq
#print axioms PaperProofs.GaussComparison.entry_eq
#print axioms PaperProofs.GaussComparison.determinant
#print axioms PaperProofs.GaussComparison.ones
#print axioms PaperProofs.GaussComparison.product
#print axioms PaperProofs.GaussComparison.evaluated

-- GaussWeight
#print axioms PaperProofs.GaussWeight.approx
#print axioms PaperProofs.GaussWeight.limit
#print axioms PaperProofs.GaussWeight.next_time
#print axioms PaperProofs.GaussWeight.disk
#print axioms PaperProofs.GaussWeight.coord
#print axioms PaperProofs.GaussWeight.shift
#print axioms PaperProofs.GaussWeight.decay
#print axioms PaperProofs.GaussWeight.tends_zero
#print axioms PaperProofs.GaussWeight.linear
#print axioms PaperProofs.GaussWeight.shifted
#print axioms PaperProofs.GaussWeight.majorant
#print axioms PaperProofs.GaussWeight.converges
#print axioms PaperProofs.GaussWeight.split
#print axioms PaperProofs.GaussWeight.tail_limit

-- GaussClearing
#print axioms PaperProofs.GaussClearing.log_bound
#print axioms PaperProofs.GaussClearing.cancel
#print axioms PaperProofs.GaussClearing.limit
#print axioms PaperProofs.GaussClearing.normal
#print axioms PaperProofs.GaussClearing.equation
#print axioms PaperProofs.GaussClearing.matrix
#print axioms PaperProofs.GaussClearing.origin

-- GaussRestriction
#print axioms PaperProofs.GaussRestriction.series_map
#print axioms PaperProofs.GaussRestriction.entry_map
#print axioms PaperProofs.GaussRestriction.period_map
#print axioms PaperProofs.GaussRestriction.cleared_map

-- GaussOverlap
#print axioms PaperProofs.GaussOverlap.weight_unit
#print axioms PaperProofs.GaussOverlap.scalar
#print axioms PaperProofs.GaussOverlap.unit
#print axioms PaperProofs.GaussOverlap.overlap
#print axioms PaperProofs.GaussOverlap.shear_map
#print axioms PaperProofs.GaussOverlap.transition_map

-- LogLimit
#print axioms PaperProofs.LogLimit.powers
#print axioms PaperProofs.LogLimit.identity
#print axioms PaperProofs.LogLimit.limit
#print axioms PaperProofs.LogLimit.tate

-- Fundamental
#print axioms PaperProofs.Fundamental.scalar_step
#print axioms PaperProofs.Fundamental.series_step
#print axioms PaperProofs.Fundamental.equations
#print axioms PaperProofs.Fundamental.S_const
#print axioms PaperProofs.Fundamental.invariant
#print axioms PaperProofs.Fundamental.cas_shift
#print axioms PaperProofs.Fundamental.delta_eq
#print axioms PaperProofs.Fundamental.Good.ne
#print axioms PaperProofs.Fundamental.wronskian
#print axioms PaperProofs.Fundamental.lower_identity
#print axioms PaperProofs.Fundamental.row
#print axioms PaperProofs.Fundamental.shift
#print axioms PaperProofs.Fundamental.logarithmic_shift
#print axioms PaperProofs.Fundamental.parameters
#print axioms PaperProofs.Fundamental.disk
#print axioms PaperProofs.Fundamental.coefficients
#print axioms PaperProofs.Fundamental.commute_expand
#print axioms PaperProofs.Fundamental.invertible
#print axioms PaperProofs.Fundamental.horizontal_aux
#print axioms PaperProofs.Fundamental.intertwine
#print axioms PaperProofs.Fundamental.horizontal

-- Bidisk
#print axioms PaperProofs.Bidisk.small
#print axioms PaperProofs.Bidisk.denom
#print axioms PaperProofs.Bidisk.factor
#print axioms PaperProofs.Bidisk.sum_bound
#print axioms PaperProofs.Bidisk.period
#print axioms PaperProofs.Bidisk.classical_limit
#print axioms PaperProofs.Bidisk.logarithm
#print axioms PaperProofs.Bidisk.normal

-- IntegralFrame
#print axioms PaperProofs.IntegralFrame.detV
#print axioms PaperProofs.IntegralFrame.detJ
#print axioms PaperProofs.IntegralFrame.basis
#print axioms PaperProofs.IntegralFrame.involution
#print axioms PaperProofs.IntegralFrame.units
#print axioms PaperProofs.IntegralFrame.ordered_det
#print axioms PaperProofs.IntegralFrame.unit_root
#print axioms PaperProofs.IntegralFrame.reduction
#print axioms PaperProofs.IntegralFrame.descent
#print axioms PaperProofs.IntegralFrame.hodge
#print axioms PaperProofs.IntegralFrame.period_unit
#print axioms PaperProofs.IntegralFrame.split
#print axioms PaperProofs.IntegralFrame.V_map
#print axioms PaperProofs.IntegralFrame.phi_eq
#print axioms PaperProofs.IntegralFrame.blocks_mul
#print axioms PaperProofs.IntegralFrame.block_unit
#print axioms PaperProofs.IntegralFrame.orbit_horizontal
#print axioms PaperProofs.IntegralFrame.overlap

-- Foreign
#print axioms PaperProofs.Foreign.scaled
#print axioms PaperProofs.Foreign.nonzero
#print axioms PaperProofs.Foreign.residue
#print axioms PaperProofs.Foreign.pole
#print axioms PaperProofs.Foreign.triangular
#print axioms PaperProofs.Foreign.V_unit
#print axioms PaperProofs.Foreign.gauge
#print axioms PaperProofs.Foreign.observed_coeff
#print axioms PaperProofs.Foreign.matrix_pole
#print axioms PaperProofs.Foreign.removable
#print axioms PaperProofs.Foreign.native
#print axioms PaperProofs.Foreign.criterion

-- Boundary
#print axioms PaperProofs.Boundary.const
#print axioms PaperProofs.Boundary.Reg.neg
#print axioms PaperProofs.Boundary.Reg.mul
#print axioms PaperProofs.Boundary.Mat.mul
#print axioms PaperProofs.Boundary.Mat.congr
#print axioms PaperProofs.Boundary.Reg.recover
#print axioms PaperProofs.Boundary.Mat.inverse
#print axioms PaperProofs.Boundary.limit_A
#print axioms PaperProofs.Boundary.det_V
#print axioms PaperProofs.Boundary.limit_V
#print axioms PaperProofs.Boundary.limit_pulled
#print axioms PaperProofs.Boundary.conjugated
#print axioms PaperProofs.Boundary.full_matrix

-- ClosedDisk
#print axioms PaperProofs.ClosedDisk.poly_bound
#print axioms PaperProofs.ClosedDisk.polynomial
#print axioms PaperProofs.ClosedDisk.Approx.add
#print axioms PaperProofs.ClosedDisk.Approx.mul
#print axioms PaperProofs.ClosedDisk.local_approx
#print axioms PaperProofs.ClosedDisk.propagation
#print axioms PaperProofs.ClosedDisk.Approx.subst
#print axioms PaperProofs.ClosedDisk.Approx.eq
#print axioms PaperProofs.ClosedDisk.weight_approx
#print axioms PaperProofs.ClosedDisk.cleared
#print axioms PaperProofs.ClosedDisk.integral_input
#print axioms PaperProofs.ClosedDisk.solution

-- RestrictedPeriod
#print axioms PaperProofs.RestrictedPeriod.congruence
#print axioms PaperProofs.RestrictedPeriod.progression
#print axioms PaperProofs.RestrictedPeriod.norm_factor
#print axioms PaperProofs.RestrictedPeriod.period
#print axioms PaperProofs.RestrictedPeriod.norm_fraction
#print axioms PaperProofs.RestrictedPeriod.sub_bound
#print axioms PaperProofs.RestrictedPeriod.harmonic
#print axioms PaperProofs.RestrictedPeriod.delta_bound
#print axioms PaperProofs.RestrictedPeriod.matrix_bound
#print axioms PaperProofs.RestrictedPeriod.restricted
#print axioms PaperProofs.RestrictedPeriod.one_residue
#print axioms PaperProofs.RestrictedPeriod.lower
#print axioms PaperProofs.RestrictedPeriod.center_norm
#print axioms PaperProofs.RestrictedPeriod.center_lower
#print axioms PaperProofs.RestrictedPeriod.sharp

-- TateLog
#print axioms PaperProofs.TateLog.derivative_formula
#print axioms PaperProofs.TateLog.product
#print axioms PaperProofs.TateLog.power
#print axioms PaperProofs.TateLog.exp_log
#print axioms PaperProofs.TateLog.expand_log
#print axioms PaperProofs.TateLog.ratio_log
#print axioms PaperProofs.TateLog.normalized_unit
#print axioms PaperProofs.TateLog.comparison

-- Cusp
#print axioms PaperProofs.Cusp.affine
#print axioms PaperProofs.Cusp.solid_obstruction
#print axioms PaperProofs.Cusp.separation
#print axioms PaperProofs.Cusp.parity
#print axioms PaperProofs.Cusp.lattice

-- RadialIntegrality
#print axioms PaperProofs.Radial.inside
#print axioms PaperProofs.Radial.vanishes
#print axioms PaperProofs.Radial.cancel
#print axioms PaperProofs.Radial.Den.mul
#print axioms PaperProofs.Radial.Den.prod
#print axioms PaperProofs.Radial.Den.pow_sub
#print axioms PaperProofs.Radial.A_fraction
#print axioms PaperProofs.Radial.A_regular
#print axioms PaperProofs.Radial.A_integral
#print axioms PaperProofs.Radial.Integral.series
#print axioms PaperProofs.Radial.recurrence
#print axioms PaperProofs.Radial.quotient_limit
#print axioms PaperProofs.Radial.remove_factor
#print axioms PaperProofs.Radial.Q_limit
#print axioms PaperProofs.Radial.power_limit
#print axioms PaperProofs.Radial.qnum_ne
#print axioms PaperProofs.Radial.qnum_prod
#print axioms PaperProofs.Radial.path
#print axioms PaperProofs.Radial.R_limit
#print axioms PaperProofs.Radial.R_regular
#print axioms PaperProofs.Radial.Cyc.poly
#print axioms PaperProofs.Radial.Cyc.mul
#print axioms PaperProofs.Radial.Cyc.sub
#print axioms PaperProofs.Radial.Cyc.sum
#print axioms PaperProofs.Radial.Cyc.prod
#print axioms PaperProofs.Radial.Cyc.power
#print axioms PaperProofs.Radial.Cyc.factor
#print axioms PaperProofs.Radial.Cyc.divide
#print axioms PaperProofs.Radial.Cyc.period
#print axioms PaperProofs.Radial.Cyc.harmonic
#print axioms PaperProofs.Radial.Cyc.log_part
#print axioms PaperProofs.Radial.Cyc.ratio
#print axioms PaperProofs.Radial.R_fraction
#print axioms PaperProofs.Radial.R_integral
#print axioms PaperProofs.Radial.integral_orbit
#print axioms PaperProofs.Radial.good_den
#print axioms PaperProofs.Radial.finite_limit
#print axioms PaperProofs.Radial.J_one
#print axioms PaperProofs.Radial.J_rigid
#print axioms PaperProofs.Radial.necessary
#print axioms PaperProofs.Radial.complement_Q
#print axioms PaperProofs.Radial.orbit_iff

-- IntegralCriterion
#print axioms PaperProofs.Radial.red_cyc
#print axioms PaperProofs.Radial.red_kernel
#print axioms PaperProofs.Radial.no_constant
#print axioms PaperProofs.Radial.algebraic_value
#print axioms PaperProofs.Radial.forced_factor
#print axioms PaperProofs.Radial.cross
#print axioms PaperProofs.Radial.integral_of_dvd
#print axioms PaperProofs.Radial.criterion
#print axioms PaperProofs.Radial.coordinate
#print axioms PaperProofs.Radial.integral_iff
#print axioms PaperProofs.Radial.quotient_series
#print axioms PaperProofs.Radial.actual_Q
#print axioms PaperProofs.Radial.four
#print axioms PaperProofs.Radial.four_integrality
#print axioms PaperProofs.Radial.same_ideal
#print axioms PaperProofs.Radial.residue
#print axioms PaperProofs.Radial.Expands.mul
#print axioms PaperProofs.Radial.Expands.sub
#print axioms PaperProofs.Radial.congruence
#print axioms PaperProofs.Radial.twisted_period

-- OrbitBlocks
#print axioms PaperProofs.Orbit.Block.index
#print axioms PaperProofs.Orbit.Block.permute
#print axioms PaperProofs.Orbit.Block.single
#print axioms PaperProofs.Orbit.Block.product
#print axioms PaperProofs.Orbit.Block.harmonic
#print axioms PaperProofs.Orbit.rawLimit
#print axioms PaperProofs.Orbit.leadingLimit
#print axioms PaperProofs.Orbit.logLimit
#print axioms PaperProofs.Orbit.Block.productLimit
#print axioms PaperProofs.Orbit.Block.sumLimit
#print axioms PaperProofs.Orbit.Block.den
#print axioms PaperProofs.Orbit.Block.complement
#print axioms PaperProofs.Orbit.phase_ne
#print axioms PaperProofs.Orbit.Block.ratioLimit
#print axioms PaperProofs.Orbit.Block.harmLimit
#print axioms PaperProofs.Orbit.Block.tail
#print axioms PaperProofs.Orbit.Block.allSum
#print axioms PaperProofs.Orbit.Block.coefficients
#print axioms PaperProofs.Orbit.phaseBound
#print axioms PaperProofs.Orbit.Block.matching
#print axioms PaperProofs.Orbit.Block.bounds
#print axioms PaperProofs.Orbit.Block.zeroOrder
#print axioms PaperProofs.Orbit.Block.blockBound
#print axioms PaperProofs.Orbit.Block.boundRatio
#print axioms PaperProofs.Orbit.logBound
#print axioms PaperProofs.Orbit.Block.majorants
#print axioms PaperProofs.Orbit.regroup
#print axioms PaperProofs.Orbit.uniformFactor
#print axioms PaperProofs.Orbit.Block.radial
#print axioms PaperProofs.Orbit.coeff_eq
#print axioms PaperProofs.Orbit.scaled_eq
#print axioms PaperProofs.Orbit.qnum_mod
#print axioms PaperProofs.Orbit.qnum_bound
#print axioms PaperProofs.Orbit.uniformRow
#print axioms PaperProofs.Orbit.transformed
#print axioms PaperProofs.Orbit.Block.divided

-- InitialDisk
#print axioms PaperProofs.InitialDisk.step
#print axioms PaperProofs.InitialDisk.expansion
#print axioms PaperProofs.InitialDisk.norm_d
#print axioms PaperProofs.InitialDisk.norm_orbit
#print axioms PaperProofs.InitialDisk.unitCast
#print axioms PaperProofs.InitialDisk.unit_d
#print axioms PaperProofs.InitialDisk.norm_power
#print axioms PaperProofs.InitialDisk.norm_qnum
#print axioms PaperProofs.InitialDisk.no_torsion
#print axioms PaperProofs.InitialDisk.d_mul
#print axioms PaperProofs.InitialDisk.d_error
#print axioms PaperProofs.InitialDisk.split
#print axioms PaperProofs.InitialDisk.small_weight
#print axioms PaperProofs.InitialDisk.weight_zero
#print axioms PaperProofs.InitialDisk.transport
#print axioms PaperProofs.InitialDisk.small_error
#print axioms PaperProofs.InitialDisk.weight_center
#print axioms PaperProofs.InitialDisk.weight_limit
#print axioms PaperProofs.InitialDisk.weight_shift
#print axioms PaperProofs.InitialDisk.translate
#print axioms PaperProofs.InitialDisk.simple_zero
#print axioms PaperProofs.InitialDisk.inverse_integer
#print axioms PaperProofs.InitialDisk.choose_limit
#print axioms PaperProofs.InitialDisk.approx_series
#print axioms PaperProofs.InitialDisk.weight_series
#print axioms PaperProofs.InitialDisk.weight_radius
#print axioms PaperProofs.InitialDisk.weight_analytic
#print axioms PaperProofs.InitialDisk.coord_shift
#print axioms PaperProofs.InitialDisk.linear_solution
#print axioms PaperProofs.InitialDisk.weight_jet
#print axioms PaperProofs.InitialDisk.local_cleared
#print axioms PaperProofs.InitialDisk.sigma_norm
#print axioms PaperProofs.InitialDisk.global_cleared
#print axioms PaperProofs.InitialDisk.fibers
#print axioms PaperProofs.InitialDisk.jet_iff
#print axioms PaperProofs.InitialDisk.homogeneous
#print axioms PaperProofs.InitialDisk.normalized

-- AnalyticFrame
#print axioms PaperProofs.InitialDisk.frame_equation
#print axioms PaperProofs.InitialDisk.slope_unit
#print axioms PaperProofs.InitialDisk.modification
#print axioms PaperProofs.InitialDisk.pole
#print axioms PaperProofs.InitialDisk.telescope
#print axioms PaperProofs.InitialDisk.shear_sum
#print axioms PaperProofs.InitialDisk.analytic_frame
#print axioms PaperProofs.InitialDisk.normal_disk

-- TateComparison
#print axioms PaperProofs.Tate.models
#print axioms PaperProofs.Tate.quadratic_lift
#print axioms PaperProofs.Tate.odd_root
#print axioms PaperProofs.Tate.even_root
#print axioms PaperProofs.Tate.even_twist
#print axioms PaperProofs.Tate.odd_twist
#print axioms PaperProofs.Tate.tate_basis
#print axioms PaperProofs.Tate.frobenius_transport

-- Schwarzian
#print axioms PaperProofs.Tate.schwarzian3
#print axioms PaperProofs.Tate.schwarzian4
#print axioms PaperProofs.Tate.schwarzian6

-- AnalyticLimits
#print axioms PaperProofs.Analytic.phaseEstimate
#print axioms PaperProofs.Analytic.phaseProduct
#print axioms PaperProofs.Analytic.zeroPhase
#print axioms PaperProofs.Analytic.logPhase
#print axioms PaperProofs.Analytic.parameterRigidity
#print axioms PaperProofs.Analytic.linearMajorant
#print axioms PaperProofs.Analytic.radialError
#print axioms PaperProofs.Analytic.diskSummable
#print axioms PaperProofs.Analytic.uniformDisk
#print axioms PaperProofs.Analytic.normalShear
#print axioms PaperProofs.Analytic.shearSeries
#print axioms PaperProofs.Analytic.shearEquation
#print axioms PaperProofs.Analytic.clearedIterate
#print axioms PaperProofs.Continuation.extendCleared
#print axioms PaperProofs.Continuation.uniqueCleared
#print axioms PaperProofs.Continuation.enterDisk
#print axioms PaperProofs.Continuation.powerContraction
#print axioms PaperProofs.Continuation.powerEnters

-- CyclotomicIntegrality
#print axioms PaperProofs.nat_isUnit_padicInt
#print axioms PaperProofs.cyclotomic_eval_one_isUnit_padicInt
#print axioms PaperProofs.cyclotomic_monic_dvd_int
#print axioms PaperProofs.cyclotomic_subst_one_add_X_isUnit
#print axioms PaperProofs.cyclotomic_prod_subst_isUnit
#print axioms PaperProofs.padic_exp_term_div_p
#print axioms PaperProofs.poly_pow_p_coeff_mod_p
#print axioms PaperProofs.dieudonne_dwork_integrality

-- CommutingShears
#print axioms PaperProofs.qnum_mul
#print axioms PaperProofs.rational_commute
#print axioms PaperProofs.disjoint
#print axioms PaperProofs.defect
#print axioms PaperProofs.degree_classification
#print axioms PaperProofs.jet_coefficients
#print axioms PaperProofs.quadratic
#print axioms PaperProofs.split_pole
#print axioms PaperProofs.native_identity
#print axioms PaperProofs.native_denominators
#print axioms PaperProofs.foreign_identity
#print axioms PaperProofs.foreign_nonzero

-- HeineTransport
#print axioms PaperProofs.Heine.detA
#print axioms PaperProofs.Heine.transport_det
#print axioms PaperProofs.Heine.excluded
#print axioms PaperProofs.Heine.first_zero
#print axioms PaperProofs.Heine.leading
#print axioms PaperProofs.Heine.heine
#print axioms PaperProofs.Heine.shift
#print axioms PaperProofs.Heine.away
#print axioms PaperProofs.Heine.iterate
#print axioms PaperProofs.Heine.nonzero
#print axioms PaperProofs.Heine.curvature
#print axioms PaperProofs.Heine.origin
#print axioms PaperProofs.Heine.poly_eval
#print axioms PaperProofs.Heine.exact_degree
#print axioms PaperProofs.Heine.unique_line

-- LatticeDichotomy
#print axioms PaperProofs.constant_intertwiner
#print axioms PaperProofs.simultaneous
#print axioms PaperProofs.finite_exception
#print axioms PaperProofs.fraction_regular
#print axioms PaperProofs.matrix_regular
#print axioms PaperProofs.gauge_regular
#print axioms PaperProofs.pole_persists

-- PoleClearingAndObstructions
#print axioms PaperProofs.unipotent_centralizer
#print axioms PaperProofs.cusp_obstruction
#print axioms PaperProofs.clearing
#print axioms PaperProofs.iterate_cleared
#print axioms PaperProofs.residue
#print axioms PaperProofs.boundary
#print axioms PaperProofs.kernel_line
#print axioms PaperProofs.centralizer
#print axioms PaperProofs.centralizer_legendre
#print axioms PaperProofs.diag_pow
#print axioms PaperProofs.inverse_transport
#print axioms PaperProofs.two_point

-- ShiraiJet
#print axioms PaperProofs.qnum_zero
#print axioms PaperProofs.jet_solution
#print axioms PaperProofs.jet_iff
#print axioms PaperProofs.conjugate_entry
#print axioms PaperProofs.filtered_failure
#print axioms PaperProofs.padic_jet
#print axioms PaperProofs.polynomial_failure
