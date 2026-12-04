import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146741_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146741_aux

theorem PEqualNP.Outside.L_meta_146741 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248961058150101879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146741_aux.witness, PEqualNP.Outside.L_meta_146741_aux.basis, by decide, ?_⟩
  decide +kernel
