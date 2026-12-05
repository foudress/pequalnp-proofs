import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170161_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.and, [12, 4]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170161_aux

theorem PEqualNP.Outside.L_meta_170161 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1296755217705992192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_170161_aux.witness, PEqualNP.Outside.L_meta_170161_aux.basis, by decide, ?_⟩
  decide +kernel
