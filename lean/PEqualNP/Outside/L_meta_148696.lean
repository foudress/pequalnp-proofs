import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148696_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148696_aux

theorem PEqualNP.Outside.L_meta_148696 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084821113298489088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148696_aux.witness, PEqualNP.Outside.L_meta_148696_aux.basis, by decide, ?_⟩
  decide +kernel
