import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148612_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148612_aux

theorem PEqualNP.Outside.L_meta_148612 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521811619938304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148612_aux.witness, PEqualNP.Outside.L_meta_148612_aux.basis, by decide, ?_⟩
  decide +kernel
