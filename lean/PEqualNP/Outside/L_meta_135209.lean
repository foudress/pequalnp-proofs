import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135209_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135209_aux

theorem PEqualNP.Outside.L_meta_135209 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889335261033365555 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135209_aux.witness (by decide +kernel)
