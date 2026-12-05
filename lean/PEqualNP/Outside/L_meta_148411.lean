import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148411_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148411_aux

theorem PEqualNP.Outside.L_meta_148411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757311369666415820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148411_aux.witness, PEqualNP.Outside.L_meta_148411_aux.basis, by decide, ?_⟩
  decide +kernel
