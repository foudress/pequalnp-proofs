import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160691_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.and, [11, 6]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160691_aux

theorem PEqualNP.Outside.L_meta_160691 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264913582881530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160691_aux.witness, PEqualNP.Outside.L_meta_160691_aux.basis, by decide, ?_⟩
  decide +kernel
