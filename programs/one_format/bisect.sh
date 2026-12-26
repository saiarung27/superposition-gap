#!/bin/bash
# smallest P (to about 4 percent) for which sizes.c finds exact weights; prints the last success
# usage: ./bisect.sh m C v lo hi iterations seed
m=$1; C=$2; v=$3; lo=$4; hi=$5; it=$6; s=$7; best=""
while [ $((hi-lo)) -gt $((hi/25+1)) ]; do P=$(((lo+hi)/2)); r=$(./sizes $m $C $P $v $s $it); if [[ $r == *EXACT* ]]; then hi=$P; best="$r"; else lo=$P; fi; done
[ -z "$best" ] && best=$(./sizes $m $C $hi $v $s $it); echo "$best"
