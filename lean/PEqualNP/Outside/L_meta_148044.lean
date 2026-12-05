import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148044_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [6, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148044_aux

theorem PEqualNP.Outside.L_meta_148044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038287078103187456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148044_aux.witness, PEqualNP.Outside.L_meta_148044_aux.basis, by decide, ?_⟩
  decide +kernel
