import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150278_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150278_aux

theorem PEqualNP.Outside.L_meta_150278 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388627985093888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150278_aux.witness, PEqualNP.Outside.L_meta_150278_aux.basis, by decide, ?_⟩
  decide +kernel
