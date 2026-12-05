import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143199_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143199_aux

theorem PEqualNP.Outside.L_meta_143199 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777215720674815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143199_aux.witness, PEqualNP.Outside.L_meta_143199_aux.basis, by decide, ?_⟩
  decide +kernel
