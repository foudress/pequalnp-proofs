import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147814_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147814_aux

theorem PEqualNP.Outside.L_meta_147814 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93823560602880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147814_aux.witness, PEqualNP.Outside.L_meta_147814_aux.basis, by decide, ?_⟩
  decide +kernel
