import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143822_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143822_aux

theorem PEqualNP.Outside.L_meta_143822 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082228416886602480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_143822_aux.witness, PEqualNP.Outside.L_meta_143822_aux.basis, by decide, ?_⟩
  decide +kernel
