import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159319_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159319_aux

theorem PEqualNP.Outside.L_meta_159319 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1125896470921215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159319_aux.witness, PEqualNP.Outside.L_meta_159319_aux.basis, by decide, ?_⟩
  decide +kernel
