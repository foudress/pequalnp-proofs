import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140968_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140968_aux

theorem PEqualNP.Outside.L_meta_140968 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71870677061206015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_140968_aux.witness, PEqualNP.Outside.L_meta_140968_aux.basis, by decide, ?_⟩
  decide +kernel
