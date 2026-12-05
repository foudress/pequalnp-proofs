import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149047_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [1, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149047_aux

theorem PEqualNP.Outside.L_meta_149047 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766402458224479436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149047_aux.witness, PEqualNP.Outside.L_meta_149047_aux.basis, by decide, ?_⟩
  decide +kernel
