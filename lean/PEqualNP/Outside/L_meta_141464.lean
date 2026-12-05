import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141464_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141464_aux

theorem PEqualNP.Outside.L_meta_141464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17347865768670326976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141464_aux.witness, PEqualNP.Outside.L_meta_141464_aux.basis, by decide, ?_⟩
  decide +kernel
