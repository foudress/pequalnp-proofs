import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165129_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165129_aux

theorem PEqualNP.Outside.L_meta_165129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738029784005869568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165129_aux.witness, PEqualNP.Outside.L_meta_165129_aux.basis, by decide, ?_⟩
  decide +kernel
