import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170760_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.or, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170760_aux

theorem PEqualNP.Outside.L_meta_170760 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14701943839011569671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_170760_aux.witness, PEqualNP.Outside.L_meta_170760_aux.basis, by decide, ?_⟩
  decide +kernel
