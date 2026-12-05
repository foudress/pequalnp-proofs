import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148601_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148601_aux

theorem PEqualNP.Outside.L_meta_148601 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3074457343470774954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148601_aux.witness, PEqualNP.Outside.L_meta_148601_aux.basis, by decide, ?_⟩
  decide +kernel
