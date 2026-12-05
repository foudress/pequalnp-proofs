import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143082_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143082_aux

theorem PEqualNP.Outside.L_meta_143082 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14753979986872412832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_143082_aux.witness, PEqualNP.Outside.L_meta_143082_aux.basis, by decide, ?_⟩
  decide +kernel
