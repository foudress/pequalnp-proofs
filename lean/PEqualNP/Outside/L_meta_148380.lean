import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148380_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148380_aux

theorem PEqualNP.Outside.L_meta_148380 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779573198060 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148380_aux.witness, PEqualNP.Outside.L_meta_148380_aux.basis, by decide, ?_⟩
  decide +kernel
