import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140925_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [8, 0]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140925_aux

theorem PEqualNP.Outside.L_meta_140925 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2449958197859975168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140925_aux.witness, PEqualNP.Outside.L_meta_140925_aux.basis, by decide, ?_⟩
  decide +kernel
