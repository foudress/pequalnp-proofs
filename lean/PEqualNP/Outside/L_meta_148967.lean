import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148967_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148967_aux

theorem PEqualNP.Outside.L_meta_148967 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529355786241179648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148967_aux.witness, PEqualNP.Outside.L_meta_148967_aux.basis, by decide, ?_⟩
  decide +kernel
