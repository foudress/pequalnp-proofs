import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148280_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [3, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148280_aux

theorem PEqualNP.Outside.L_meta_148280 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13474826163322893056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_148280_aux.witness, PEqualNP.Outside.L_meta_148280_aux.basis, by decide, ?_⟩
  decide +kernel
