import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144139_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144139_aux

theorem PEqualNP.Outside.L_meta_144139 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18436986277377955157 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144139_aux.witness, PEqualNP.Outside.L_meta_144139_aux.basis, by decide, ?_⟩
  decide +kernel
