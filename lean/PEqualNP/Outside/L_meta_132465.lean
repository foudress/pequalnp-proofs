import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132465_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.and, [13, 8]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132465_aux

theorem PEqualNP.Outside.L_meta_132465 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13326354639226209541 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132465_aux.witness (by decide +kernel)
