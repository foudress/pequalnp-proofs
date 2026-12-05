import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147441_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [5, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147441_aux

theorem PEqualNP.Outside.L_meta_147441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2531906048743178240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147441_aux.witness, PEqualNP.Outside.L_meta_147441_aux.basis, by decide, ?_⟩
  decide +kernel
