/-
  IcosaLaplacianMatrix.lean

  Radial, distance-layer bookkeeping for the seed icosahedral graph.

  This file records only the small table needed by the zero-mean monopole
  source bridge: layer multiplicities, weighted radial sums, the Green column,
  and the zero-mode-removed point source at a base vertex.
-/

import GravityCrossTerm.IcosaGreenFunctionTable

namespace A5Cosmology
namespace IcosaLaplacianMatrix

open IcosaGreenFunctionTable

/-- The number of vertices in the seed icosahedral graph. -/
def seedVertexCount : Rat := 12

/-- A radial profile compressed by graph-distance layers from a base vertex. -/
abbrev RadialProfile := IcosaDistanceLayer -> Rat

/-- Layer multiplicities in the icosahedral graph: 1, 5, 5, 1. -/
def layerWeight : IcosaDistanceLayer -> Rat
  | .self => 1
  | .adjacent => 5
  | .twoStep => 5
  | .antipodal => 1

/-- Weighted sum of a radial profile over all seed vertices. -/
def weightedLayerSum (p : RadialProfile) : Rat :=
  layerWeight .self * p .self +
  layerWeight .adjacent * p .adjacent +
  layerWeight .twoStep * p .twoStep +
  layerWeight .antipodal * p .antipodal

/-- The radial Green column, using the table fixed in `IcosaGreenFunctionTable`. -/
def seedGreenProfile : RadialProfile := greenValue

/-- The zero-mode-removed point source at the base vertex. -/
def zeroMeanPointSourceAtBase : RadialProfile
  | .self => (11 : Rat) / 12
  | .adjacent => (-1 : Rat) / 12
  | .twoStep => (-1 : Rat) / 12
  | .antipodal => (-1 : Rat) / 12

@[simp] theorem seedVertexCount_eq : seedVertexCount = 12 := rfl

@[simp] theorem layerWeight_self : layerWeight .self = 1 := rfl
@[simp] theorem layerWeight_adjacent : layerWeight .adjacent = 5 := rfl
@[simp] theorem layerWeight_twoStep : layerWeight .twoStep = 5 := rfl
@[simp] theorem layerWeight_antipodal : layerWeight .antipodal = 1 := rfl

theorem layerWeight_total_eq_seedVertexCount :
    layerWeight .self + layerWeight .adjacent +
      layerWeight .twoStep + layerWeight .antipodal = seedVertexCount := by
  norm_num [layerWeight, seedVertexCount]

@[simp] theorem seedGreenProfile_self :
    seedGreenProfile .self = (7 : Rat) / 36 := rfl

@[simp] theorem seedGreenProfile_adjacent :
    seedGreenProfile .adjacent = (1 : Rat) / 90 := rfl

@[simp] theorem seedGreenProfile_twoStep :
    seedGreenProfile .twoStep = (-7 : Rat) / 180 := rfl

@[simp] theorem seedGreenProfile_antipodal :
    seedGreenProfile .antipodal = (-1 : Rat) / 18 := rfl

@[simp] theorem zeroMeanPointSourceAtBase_self :
    zeroMeanPointSourceAtBase .self = (11 : Rat) / 12 := rfl

@[simp] theorem zeroMeanPointSourceAtBase_adjacent :
    zeroMeanPointSourceAtBase .adjacent = (-1 : Rat) / 12 := rfl

@[simp] theorem zeroMeanPointSourceAtBase_twoStep :
    zeroMeanPointSourceAtBase .twoStep = (-1 : Rat) / 12 := rfl

@[simp] theorem zeroMeanPointSourceAtBase_antipodal :
    zeroMeanPointSourceAtBase .antipodal = (-1 : Rat) / 12 := rfl

/-- The Green column has zero weighted mean. -/
theorem seedGreenProfile_weighted_sum_zero :
    weightedLayerSum seedGreenProfile = 0 := by
  norm_num [weightedLayerSum, seedGreenProfile, greenValue, layerWeight]

/-- The base point source with uniform background removed has total charge zero. -/
theorem zeroMeanPointSourceAtBase_weighted_sum_zero :
    weightedLayerSum zeroMeanPointSourceAtBase = 0 := by
  norm_num [weightedLayerSum, zeroMeanPointSourceAtBase, layerWeight]

end IcosaLaplacianMatrix
end A5Cosmology
