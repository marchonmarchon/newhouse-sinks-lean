import AffineCantor
import AmbientCrossUpdate
import AsymptoticSections
import AsymptoticTilt
import AxisChart
import BaseDiffeo
import BigChart
import BinaryInterval
import BoundedDistortion
import CantorRefinement
import ChartAction
import ChartBaire
import ChartDensity
import ChartJets
import ChartLift
import ChartModel
import ChartProduct
import ChartSmall
import ChartTests
import ChartTransport
import ChartTransportLinear
import ClassicalNewhouse1996
import ClassicalTheorem
import Closing
import CompactManifold
import ConcreteLoop
import ContactTilt
import CoupledGap
import CrossHorseshoe
import DiffeoBaire
import DiffeoJets
import DiffeoTopology
import DilationIsotopy
import DyadicLayers
import DynamicalCantor
import DynamicalContacts
import ExplicitBands
import FiniteBranchThickness
import FirstHorseshoeSlope
import FlexApprox
import FlexBase
import FlexClosing
import FlexCode
import FlexCompare
import FlexCone
import FlexCross
import FlexCylinders
import FlexDerivative
import FlexField
import FlexForward
import FlexGate
import FlexHolonomy
import FlexInverse
import FlexJets
import FlexLamination
import FlexLimit
import FlexMap
import FlexNeighborhood
import FlexOrbit
import FlexPlacement
import FlexPlaques
import FlexProduct
import FlexRank
import FlexRegion
import FlexRun
import FlexSecants
import FlexSlopes
import FlexSupport
import FlexTree
import FlexWord
import FoldedDomain
import GateGeometry
import GermChart
import GraphAmbient
import GraphCenter
import GraphCore
import GraphData
import GraphDifferentials
import GraphError
import GraphHorizontal
import GraphInvariant
import GraphInverse
import GraphLimit
import GraphLocal
import GraphLoop
import GraphNormal
import GraphProject
import GraphRank
import GraphRestriction
import GraphSequence
import GraphSplit
import HolonomyThickness
import HorseshoePlaques
import JointRegularity
import LayerParameters
import LeafHolonomy
import LeafTangencies
import LeafTransport
import LiftedBirth
import LinkedAmbient
import LinkedCoexistence
import LinkedCore
import LinkedFamily
import LinkedItinerary
import LinkedLoops
import LinkedSinks
import LinkedTangencies
import LocalAttraction
import LocalItinerary1996
import LocalModel
import LocalPerturbation
import LocalThickness
import LongExcursion
import LoopTails
import ManifoldPass
import ModelPassage
import ModelTransport
import MovingSections
import MovingTangency
import Multipliers
import NearCriticalHorseshoe
import NearCriticalSlope
import NearCriticalThickness
import NewhouseGap
import NonlinearBridge1996
import NonlinearPass
import NonlinearReturn1996
import OneSidedLeaves
import OpenDomain
import OrbitTilt
import ParabolaContact
import ParameterInterval
import PassConjugacy
import PassRank
import PatchLift
import PhysicalLoop
import ProductControls
import ProductLift
import ProtectedBirth
import QuadraticBirth
import QuadraticContact
import QuadraticResidual
import RankProfile
import RankedBridges
import RelativeSlope
import Renewal
import ReturnHorseshoe
import ReturnUnfolding
import RussianDiskTransport
import RussianNonlinearChart
import RussianRescaling2008
import RussianTheorem
import RussianThicknessChoice
import RussianTransverseConnection
import SaddleClosing
import SaddlePassage
import SecondOrderLeaves
import ShiftDynamics
import SignedDistortion
import SinkPersistence
import SmallSaddle
import SmallSeries
import SmoothCoexistence
import SmoothFixedPoint
import SmoothLocalization
import SmoothQuadratic
import StripBase
import StripBirth
import StripDomain
import StripWords
import SupportedLift
import SurfaceNewhouse
import SurvivorLeaves
import TailCharts
import TangentCorrection
import TentSurvivor
import TentThickness
import Thickness
import TransversalContacts
import TransverseProjection
import UniformChange
import UniformSequenceJets
import WhitneyTopology
import Lean.Util.CollectAxioms
import Lean.Elab.Command

private def projectModules : Array String := #["AffineCantor", "AmbientCrossUpdate", "AsymptoticSections", "AsymptoticTilt", "AxisChart", "BaseDiffeo", "BigChart", "BinaryInterval", "BoundedDistortion", "CantorRefinement", "ChartAction", "ChartBaire", "ChartDensity", "ChartJets", "ChartLift", "ChartModel", "ChartProduct", "ChartSmall", "ChartTests", "ChartTransport", "ChartTransportLinear", "ClassicalNewhouse1996", "ClassicalTheorem", "Closing", "CompactManifold", "ConcreteLoop", "ContactTilt", "CoupledGap", "CrossHorseshoe", "DiffeoBaire", "DiffeoJets", "DiffeoTopology", "DilationIsotopy", "DyadicLayers", "DynamicalCantor", "DynamicalContacts", "ExplicitBands", "FiniteBranchThickness", "FirstHorseshoeSlope", "FlexApprox", "FlexBase", "FlexClosing", "FlexCode", "FlexCompare", "FlexCone", "FlexCross", "FlexCylinders", "FlexDerivative", "FlexField", "FlexForward", "FlexGate", "FlexHolonomy", "FlexInverse", "FlexJets", "FlexLamination", "FlexLimit", "FlexMap", "FlexNeighborhood", "FlexOrbit", "FlexPlacement", "FlexPlaques", "FlexProduct", "FlexRank", "FlexRegion", "FlexRun", "FlexSecants", "FlexSlopes", "FlexSupport", "FlexTree", "FlexWord", "FoldedDomain", "GateGeometry", "GermChart", "GraphAmbient", "GraphCenter", "GraphCore", "GraphData", "GraphDifferentials", "GraphError", "GraphHorizontal", "GraphInvariant", "GraphInverse", "GraphLimit", "GraphLocal", "GraphLoop", "GraphNormal", "GraphProject", "GraphRank", "GraphRestriction", "GraphSequence", "GraphSplit", "HolonomyThickness", "HorseshoePlaques", "JointRegularity", "LayerParameters", "LeafHolonomy", "LeafTangencies", "LeafTransport", "LiftedBirth", "LinkedAmbient", "LinkedCoexistence", "LinkedCore", "LinkedFamily", "LinkedItinerary", "LinkedLoops", "LinkedSinks", "LinkedTangencies", "LocalAttraction", "LocalItinerary1996", "LocalModel", "LocalPerturbation", "LocalThickness", "LongExcursion", "LoopTails", "ManifoldPass", "ModelPassage", "ModelTransport", "MovingSections", "MovingTangency", "Multipliers", "NearCriticalHorseshoe", "NearCriticalSlope", "NearCriticalThickness", "NewhouseGap", "NonlinearBridge1996", "NonlinearPass", "NonlinearReturn1996", "OneSidedLeaves", "OpenDomain", "OrbitTilt", "ParabolaContact", "ParameterInterval", "PassConjugacy", "PassRank", "PatchLift", "PhysicalLoop", "ProductControls", "ProductLift", "ProtectedBirth", "QuadraticBirth", "QuadraticContact", "QuadraticResidual", "RankProfile", "RankedBridges", "RelativeSlope", "Renewal", "ReturnHorseshoe", "ReturnUnfolding", "RussianDiskTransport", "RussianNonlinearChart", "RussianRescaling2008", "RussianTheorem", "RussianThicknessChoice", "RussianTransverseConnection", "SaddleClosing", "SaddlePassage", "SecondOrderLeaves", "ShiftDynamics", "SignedDistortion", "SinkPersistence", "SmallSaddle", "SmallSeries", "SmoothCoexistence", "SmoothFixedPoint", "SmoothLocalization", "SmoothQuadratic", "StripBase", "StripBirth", "StripDomain", "StripWords", "SupportedLift", "SurfaceNewhouse", "SurvivorLeaves", "TailCharts", "TangentCorrection", "TentSurvivor", "TentThickness", "Thickness", "TransversalContacts", "TransverseProjection", "UniformChange", "UniformSequenceJets", "WhitneyTopology"]

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut found := 0
  let mut main := 0
  let mut checked := 0
  let mut auditState : CollectAxioms.State := {}
  for idx in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[idx]!
    unless projectModules.contains name.toString do continue
    found := found + 1
    for ci in env.header.moduleData[idx]!.constants do
      if ci.isAxiom then throwError "Local axiom {ci.name}"
      if let .thmInfo _ := ci then
        checked := checked + 1
        unless ci.name.isInternal do main := main + 1
        auditState := (((CollectAxioms.collect ci.name).run env).run auditState).2
  for ax in auditState.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  unless found == projectModules.size do
    throwError "Missing modules. Found {found} of {projectModules.size}"
  logInfo m!"Checked {checked} theorem declarations ({main} non-internal names) across {found} modules. Axioms {auditState.axioms}"
