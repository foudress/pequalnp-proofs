import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149092_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [0, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149092_aux

theorem PEqualNP.Outside.L_meta_149092 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223513324098945024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149092_aux.witness, PEqualNP.Outside.L_meta_149092_aux.basis, by decide, ?_⟩
  decide +kernel
