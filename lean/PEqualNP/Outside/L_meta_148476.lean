import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148476_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148476_aux

theorem PEqualNP.Outside.L_meta_148476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52636626953437183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_148476_aux.witness, PEqualNP.Outside.L_meta_148476_aux.basis, by decide, ?_⟩
  decide +kernel
