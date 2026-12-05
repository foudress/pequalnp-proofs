import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142418_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142418_aux

theorem PEqualNP.Outside.L_meta_142418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1225259474395135744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142418_aux.witness, PEqualNP.Outside.L_meta_142418_aux.basis, by decide, ?_⟩
  decide +kernel
