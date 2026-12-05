import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141063_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 5]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141063_aux

theorem PEqualNP.Outside.L_meta_141063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422817601177518080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141063_aux.witness, PEqualNP.Outside.L_meta_141063_aux.basis, by decide, ?_⟩
  decide +kernel
