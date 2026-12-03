import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135061_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_135061_aux

theorem PEqualNP.Outside.L_meta_135061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18206307930335062783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135061_aux.witness (by decide +kernel)
